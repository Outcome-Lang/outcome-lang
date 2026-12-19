module C = Oc_core
module CC = Compiler_certificate
module K = Compiler_codec
module D = Compiler_dag
module Q = Compiler_schema
module S = Cert_codec
open Olart
let require b why = if not b then failwith why
let expect = function Ok x -> x | Error s -> failwith s
let rejects name f =
  match f () with
  | _ -> failwith ("accepted " ^ name)
  | exception Bad _ -> ()
let fields = function
  | L [A version; nodes; L rows; g; m] when version = CC.proof_format -> nodes,rows,g,m
  | _ -> failwith "compiler proof shape"
let rebuild nodes rows g m = L [A CC.proof_format;nodes;L rows;g;m]
let compile source = (Elab.compile source).Elab.prog
let verify p bytes proof = CC.verify ~steps:1_000_000 ~program:p ~artifact:bytes proof
let bytes m = match C.encode0 m with
  | None -> failwith "fixture is not encodable" | Some cs -> String.of_seq (List.to_seq cs)

let () =
  let sources = [
    "constant", "input req(n: int)\noutput out(n: int)\nout(1) :- req(n).\n";
    "arithmetic", "input req(n: int)\noutput out(n: int)\nout((n + 1) * (n - 2)) :- req(n).\n";
    "branches", "input req(n: int)\noutput out(n: int)\nout(n) :- req(n), n >= 0.\nout(0) :- req(n), n < 0.\n";
    "state", "input req(n: int)\nstate saved(n: int)\noutput out(n: int)\nnext saved(n) :- req(n).\nout(n) :- saved(n).\n";
    "keep_copy", "input req(n: int)\nstate saved(n: int)\noutput out(n: int)\nnext saved(n) :- saved(n).\nnext saved(n) :- req(n).\nout(n) :- saved(n).\n";
    "join", "input left(id: int, n: int)\ninput right(id: int, n: int)\noutput out(n: int)\nout(a + b) :- left(i, a), right(i, b).\n";
    "negation", "input req(n: int)\nstate blocked(n: int)\noutput out(n: int)\nout(n) :- req(n), not blocked(n).\n";
    "recursive", "input edge(a: int, b: int)\nview reach(a: int, b: int)\noutput out(a: int, b: int)\nreach(a, b) :- edge(a, b).\nreach(a, c) :- reach(a, b), edge(b, c).\nout(a, b) :- reach(a, b).\n";
    "strings", "input req(s: str)\noutput out(s: str)\nout(\"a\" ++ s ++ \"z\") :- req(s).\n";
    "fold", "input req(n: int)\noutput out(n: int)\nout(fold [n, n + 1] from 0 with (x, a) => a + x) :- req(n).\n";
    (* compiles under the proved library since collect rows are sorted and grouped there (#157) *)
    "aggregate", "input line(id: int, n: int)\noutput total(id: int, n: int)\ntotal(i, sum(n)) :- line(i, n).\n";
  ] in
  let fixtures = List.map (fun (name,source) ->
    let p = compile source in
    let start = Unix.gettimeofday () in
    let expected,k = expect (Cert_backend.generate p) in
    let original_time = Unix.gettimeofday () -. start in
    let artifact,proof = Compiler_prover.issue p in
    require (artifact = expected) (name ^ ": optimized compiler output changed");
    let serialized = to_string proof in
    let proof = S.parse serialized in
    let start = Unix.gettimeofday () in
    require (verify p artifact proof = k) (name ^ ": codec differs");
    Printf.printf "compiler certificates: %s: %d-byte WASM, %d-byte proof; backend %.3fs, check %.3fs\n%!"
      name (String.length artifact) (String.length serialized) original_time (Unix.gettimeofday () -. start);
    p,artifact,proof) sources in
  (* the Wasm compiler refuses a state relation with a list column by design *)
  let unsupported = compile "input req(n: int)\nstate saved(ns: list<int>)\noutput out(n: int)\nnext saved([n]) :- req(n).\nout(n) :- req(n).\n" in
  require (Result.is_error (Cert_backend.generate unsupported)) "a state relation with a list column must be refused";
  rejects "unsupported primitive in producer" (fun () -> Compiler_prover.issue unsupported);
  let p,artifact,proof = List.hd fixtures in
  let nodes,rows,g,m = fields proof in
  require (List.length rows > 3) "fixture must have child equations";
  rejects "missing all compiler equations" (fun () -> verify p artifact (rebuild nodes [] g m));
  rejects "missing compiler child" (fun () -> verify p artifact (rebuild nodes (List.tl rows) g m));
  rejects "forward compiler dependencies" (fun () -> verify p artifact (rebuild nodes (List.rev rows) g m));
  rejects "duplicate compiler equation" (fun () -> verify p artifact (rebuild nodes (List.hd rows :: rows) g m));
  rejects "wrong GIR root" (fun () -> verify p artifact (rebuild nodes rows m m));
  rejects "wrong WASM root" (fun () -> verify p artifact (rebuild nodes rows g g));
  rejects "compiler equation budget" (fun () -> CC.verify ~steps:1 ~program:p ~artifact proof);
  let _,other,other_proof = List.nth fixtures 1 in
  rejects "another app's WASM and entire proof" (fun () -> verify p other other_proof);
  let ns = match nodes with L ns -> ns | _ -> assert false in
  rejects "cyclic value graph" (fun () -> verify p artifact
    (rebuild (L (List.mapi (fun i x -> if i=0 then L [S "t0"; L [A "0"]] else x) ns)) rows g m));
  rejects "unknown value constructor" (fun () -> verify p artifact
    (rebuild (L (List.mapi (fun i -> function L (_ :: entries) when i=0 -> L (S "unknown" :: entries) | x -> x) ns)) rows g m));
  rejects "duplicate value" (fun () -> verify p artifact (rebuild (L (ns @ [List.hd ns])) rows g m));
  rejects "exponential data graph" (fun () -> D.of_sx (L [L (S "test" :: List.init 24 (fun i ->
    L (if i = 0 then [] else [S.num (i-1); S.num (i-1)])))]));
  rejects "empty compiler node group" (fun () -> D.of_sx (L [L [S "test"]]));
  rejects "noncanonical integer" (fun () -> D.parse_nat "00");
  rejects "noncanonical big integer" (fun () -> D.parse_big "+1");
  let pool = D.of_sx nodes in
  let dec = K.decoder pool in K.preload dec;
  let typed_rows = List.map (fun i -> K.decode_row dec (S.nat i)) rows in
  let gir = K.decode_gir dec (S.nat g) and module_ = K.decode_wasm dec (S.nat m) in
  let forge ?(append = []) ?(extra = fun _ -> ()) change_rows change_module =
    let pool = D.create () in let enc = K.encoder pool in
    let rows = List.map (fun row -> S.num (K.encode_row enc row))
      (List.map change_rows typed_rows @ append) in
    let changed = change_module module_ in
    let g = S.num (K.encode_gir enc gir) and m = S.num (K.encode_wasm enc changed) in
    extra enc;
    bytes changed, rebuild (D.to_sx pool) rows g m in
  let unused = Q.Expr ({Q.slots=0; positions=[]; term=C.CConst (C.VInt (Big_int_Z.big_int_of_int 7421))},
    Some (C.XConst (C.GI (Big_int_Z.big_int_of_int 7421)))) in
  let _,forged = forge ~append:[unused] Fun.id Fun.id in
  require (verify p artifact forged = verify p artifact proof)
    "independently checked redundant evidence changed the result";
  let missing = match unused with Q.Expr (q,_) -> Q.Expr (q,None) | _ -> assert false in
  let _,forged = forge ~append:[missing] Fun.id Fun.id in
  rejects "failed row cannot certify success" (fun () -> verify p artifact forged);
  let false_row = match unused with Q.Expr (q,_) -> Q.Expr (q,Some C.XBail) | _ -> assert false in
  let _,forged = forge ~append:[false_row] Fun.id Fun.id in
  rejects "forged unused equation must also be checked" (fun () -> verify p artifact forged);
  let _,forged = forge ~extra:(fun enc -> ignore (K.encode_row enc unused)) Fun.id Fun.id in
  rejects "unused but well-typed data" (fun () -> verify p artifact forged);
  let _,forged = forge (function
    | Q.Expr (q, answer) -> Q.Expr ({q with Q.positions = List.map succ q.positions}, answer)
    | row -> row) Fun.id in
  rejects "tampered expression environment" (fun () -> verify p artifact forged);
  let _,forged = forge (function
    | Q.Wasm (q, answer) -> Q.Wasm ({q with Q.before = {q.before with C.c_data = 'X' :: q.before.c_data}}, answer)
    | row -> row) Fun.id in
  rejects "tampered data allocation state" (fun () -> verify p artifact forged);
  let evil,forged = forge Fun.id (fun m -> {m with C.wm_funcs = m.C.wm_funcs @ [
    {C.fn_params=[]; fn_results=[]; fn_locals=[]; fn_body=[C.INop]}]}) in
  rejects "extra function with fresh binary and proof graph" (fun () -> verify p evil forged);
  let evil,forged = forge (function
    | Q.Wasm (q, Some ((t,code),c)) -> Q.Wasm (q, Some ((t,code @ [C.INop]),c))
    | row -> row) Fun.id in
  rejects "forged expression results throughout the proof" (fun () -> verify p evil forged);
  require (Wasm_match.check module_ artifact) "binary matcher roundtrip";
  for i = 0 to min 255 (String.length artifact - 1) do
    let k = i * String.length artifact / 256 in
    let b = Bytes.of_string artifact in
    Bytes.set b k (Char.chr (Char.code (Bytes.get b k) lxor 1));
    require (not (Wasm_match.check module_ (Bytes.to_string b))) "binary mutation accepted"
  done;
  require (not (Wasm_match.check module_ (artifact ^ "\000\001\000"))) "extra custom section accepted";
  print_endline "compiler certificates: child dependencies, forged roots/results, cyclic graphs and whole-binary coverage checked"
