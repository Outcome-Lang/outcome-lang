(* Representation differential tests, not WASM execution/typechecking tests.
   Cover leaf immediates and nested sections independently of compiler fixtures. *)
module C = Oc_core
let require b msg = if not b then failwith msg
let z = Big_int_Z.big_int_of_int
let rng = Random.State.make [| 63851 |]
let rand n = Random.State.int rng n
let pick xs = List.nth xs (rand (List.length xs))
let vt () = pick [C.I32; C.I64]
let opt f = if rand 2 = 0 then None else Some (f ())
let seq n f = List.init (rand n) (fun _ -> f ())
let constant () = pick [z 0; z 1; z (-1); z 127; z (-128); z 65536;
  Big_int_Z.power_int_positive_int 2 31; Big_int_Z.power_int_positive_int 2 63]
let leaf () =
  let t = vt () in
  let options = [
    C.IConst (t, constant ());
    C.IBin (t, pick [C.BAdd0; C.BSub; C.BMul0; C.BDivS; C.BDivU; C.BRemS;
      C.BRemU; C.BAnd; C.BOr; C.BXor; C.BShl; C.BShrS; C.BShrU]);
    C.IRel (t, pick [C.REq; C.RNe; C.RLtS; C.RLtU; C.RLeS; C.RLeU;
      C.RGtS; C.RGtU; C.RGeS; C.RGeU]);
    C.IEqz t; C.IWrap; C.IExtendS; C.IExtendU; C.IDrop; C.ISelect; C.INop;
    C.ILocalGet (rand 300); C.ILocalSet (rand 300); C.ILocalTee (rand 300);
    C.IGlobalGet (rand 300); C.IGlobalSet (rand 300);
    C.ILoad (t, opt (fun () -> pick [C.P8; C.P16], pick [C.SX_S; C.SX_U]), z (rand 100000));
    C.IStore (t, opt (fun () -> pick [C.P8; C.P16]), z (rand 100000));
    C.ILoad (C.I64, Some (C.P32, C.SX_U), z 0);
    C.IStore (C.I64, Some C.P32, z 0);
    C.IMemSize; C.IMemGrow; C.IMemFill; C.IMemCopy;
    C.IBr (rand 300); C.IBrIf (rand 300); C.IReturn; C.ICall (rand 300); C.IUnreachable
  ] in pick options
let rec instruction depth = if depth = 0 then leaf () else
  let code () = seq 5 (fun () -> instruction (depth - 1)) in
  match rand 6 with
  | 0 -> C.IBlock (opt vt, code ())
  | 1 -> C.ILoop (opt vt, code ())
  | 2 -> C.IIf0 (opt vt, code (), code ())
  | _ -> leaf ()
let make_module () = {
  C.wm_funcs = seq 6 (fun () -> {C.fn_params = seq 5 vt; fn_results = seq 3 vt;
    fn_locals = seq 300 vt; fn_body = seq 12 (fun () -> instruction 3)});
  wm_globals = seq 5 (fun () -> {C.gl_type=vt (); gl_mut=rand 2=0; gl_init=constant ()});
  wm_mem_min = z 1; wm_mem_max = opt (fun () -> z (2 + rand 100));
  wm_data = seq 5 (fun () -> {C.d_offset = z (rand 10000);
    d_bytes = seq 200 (fun () -> Char.chr (rand 256))});
  wm_exports = seq 5 (fun () -> String.init (rand 40) (fun _ -> Char.chr (rand 256)),
    pick [C.EFunc (rand 300); C.EMem; C.EGlobal (rand 300)])
}
let () =
  for _ = 1 to 1000 do
    let m = make_module () in
    let raw = match C.encode0 m with
      | Some b -> String.of_seq (List.to_seq b) | None -> failwith "unencodable matcher fixture" in
    require (Wasm_match.check m raw) "streaming matcher disagrees with original encoder";
    let b = Bytes.of_string raw in let i = rand (Bytes.length b) in
    Bytes.set b i (Char.chr (Char.code (Bytes.get b i) lxor 1));
    require (not (Wasm_match.check m (Bytes.to_string b))) "changed binary accepted";
    require (not (Wasm_match.check m (String.sub raw 0 (rand (String.length raw))))) "truncated binary accepted";
    require (not (Wasm_match.check m (raw ^ "\000\001\000"))) "extra section accepted";
    (* Replace the first section size by an overlong encoding of the same value. *)
    let stop = ref 9 in
    while Char.code raw.[!stop] land 128 <> 0 do incr stop done;
    let padded = String.sub raw 0 !stop ^ String.make 1 (Char.chr (Char.code raw.[!stop] lor 128)) ^
      "\000" ^ String.sub raw (!stop + 1) (String.length raw - !stop - 1) in
    require (not (Wasm_match.check m padded)) "noncanonical section length accepted"
  done;
  print_endline "WASM matcher: 1000 varied modules agree with encoder; mutations, truncation, overlong sizes and extra sections rejected"
