(* The Wasm backend's tick (OL_GEN_KIND=w, research_notes/wasm_backend.md):
   a program's GIR tick ([GirGen.gen]) compiled by the extracted compiler
   ([GirWasm.compile_tick], proved in theories/GirWasmProof.v), encoded by
   the extracted encoder ([WasmSubEncode.encode], trusted), run by wasmtime
   (trusted) with its facts through the proved codec ([WasmCodec], via
   Wasmio). TRUSTED glue only: the order of the calls of the module's
   entry ABI (reset, write the inputs at its result, alloc past them, tick,
   read the outputs at its result), as GirWasm.v documents it.

   The primitives come from [GirWasmBench.bench_lib], an UNPROVED library
   for benchmarks until the proved one (WasmPrims) lands: every result is
   still checked against the interpreter wherever OL_GEN=check is honoured. *)

module C = Oc_core

let string_of_chars (l : char list) : string =
  let b = Buffer.create (List.length l) in
  List.iter (Buffer.add_char b) l;
  Buffer.contents b

(* the column types of each relation of [rs], by the program's declarations *)
let schemas (p : C.prog) (rs : C.rel list) : C.ty list list option =
  let rec go = function
    | [] -> Some []
    | r :: rs -> (match C.cols p.C.decls r, go rs with Some ts, Some tss -> Some (ts :: tss) | _ -> None)
  in
  go rs

(* The module of [g]'s tick: its binary, and the input and output schemas. *)
let tick_module (p : C.prog) (g : C.gcode) : (string * C.ty list list * C.ty list list, string) result =
  match schemas p g.C.gc_rels, schemas p (g.C.gc_outs @ g.C.gc_states) with
  | Some ins, Some outs -> (
      match C.compile_tick C.bench_lib 0 g.C.gc_prog ins outs with
      | None -> Error "the Wasm compiler refuses this program (a type it cannot lay out, or a primitive the library lacks)"
      | Some m -> (
          match C.encode0 m with
          | Some bytes -> Ok (string_of_chars bytes, ins, outs)
          | None -> Error "the encoder refuses the module"))
  | _ -> Error "a relation without declared columns"

let ( let* ) = Result.bind

(* The tick as [GirGen.ir_exec] takes it: each input relation's rows in,
   each output's rows out; None on a trap (a bail) or anything the codec
   refuses. *)
let tick_fn (i : Wasmrt.inst) (ins : C.ty list list) (outs : C.ty list list) : (C.value list list list -> C.value list list list option, string) result =
  let* reset = Wasmrt.func i "reset" ":i" in
  let* alloc = Wasmrt.func i "alloc" "i:i" in
  let* tick = Wasmrt.func i "tick" "i:i" in
  (* a relation with columns the codec does not handle (products, sums,
     lists) can only be passed empty, as a relation of no columns *)
  let flat_ty (t : C.ty) = match t with C.TInt | C.TBool | C.TStr | C.TUnit -> true | _ -> false in
  let enc_ins = List.map (fun ts -> if List.for_all flat_ty ts then ts else []) ins in
  let passable facts = List.for_all2 (fun ts rows -> List.for_all flat_ty ts || rows = []) ins facts in
  let prof = Sys.getenv_opt "OL_WASM_PROF" = Some "1" in
  (* OL_WASM_TICK_ONLY=1 (benchmarks of the module alone): after the first
     tick, outputs are not decoded again; the first tick's are returned *)
  let tick_only = Sys.getenv_opt "OL_WASM_TICK_ONLY" = Some "1" in
  let last = ref None in
  let t_enc = ref 0. and t_tick = ref 0. and t_dec = ref 0. and calls = ref 0 in
  if prof then at_exit (fun () ->
    Printf.eprintf "wasm prof: %d ticks, encode+write %.1f us, tick %.1f us, read+decode %.1f us (per tick)
"
      !calls (!t_enc /. float !calls *. 1e6) (!t_tick /. float !calls *. 1e6) (!t_dec /. float !calls *. 1e6));
  let timed r f = if prof then (let t0 = Unix.gettimeofday () in let x = f () in r := !r +. (Unix.gettimeofday () -. t0); x) else f () in
  Ok
    (fun facts ->
      incr calls;
      if List.length facts <> List.length ins || not (passable facts) then None else
      match Wasmrt.call reset [||] with
      | None -> None
      | Some base -> (
          match timed t_enc (fun () -> Wasmio.write_rels i enc_ins facts base) with
          | None -> None
          | Some len -> (
              match Wasmrt.call alloc [| len |] with
              | None -> None
              | Some _ -> (
                  match timed t_tick (fun () -> Wasmrt.call tick [| base |]) with
                  | None -> None
                  | Some h -> timed t_dec (fun () ->
                      (* the codec reads the memory as one copy, not byte by byte through the bindings *)
                      match (if tick_only then !last else None) with
                      | Some r -> r
                      | None ->
                      let r = Wasmrt.read i 0 (Wasmrt.mem_size i) in
                      let res = match r with
                      | None -> None
                      | Some mem ->
                          let n = String.length mem in
                          C.decode_rels (fun a -> if a >= 0 && a < n then Some (String.unsafe_get mem a) else None) outs
                            (h land 0xffffffff) in
                      last := Some res; res)))))

(* Compiles [g]'s tick, instantiates it, and registers it for [GirGen.ir_exec]
   on [g]'s program (Gir_hook.Exec). *)
let register (p : C.prog) (g : C.gcode) : (unit, string) result =
  let* bytes, ins, outs = tick_module p g in
  let* m = Wasmrt.compile bytes in
  let* i = Wasmrt.instantiate m in
  let* f = tick_fn i ins outs in
  Gir_hook.register Gir_hook.Exec (Obj.repr g.C.gc_prog) (fun x -> Obj.repr (f (Obj.obj x)));
  Ok ()

(* ---- diagnostics (OL_WASM_DIAG=1): why the compiler refuses a program ---- *)

let rec gty_str (t : C.gty) : string =
  match t with
  | C.YBot -> "bot" | C.YU -> "unit" | C.YB -> "bool" | C.YI -> "int" | C.YS -> "str"
  | C.YT ts -> "(" ^ String.concat ", " (List.map gty_str ts) ^ ")"
  | C.YSum (a, b) -> "sum(" ^ gty_str a ^ ", " ^ gty_str b ^ ")"
  | C.YL t -> "list<" ^ gty_str t ^ ">" | C.YA t -> "arr<" ^ gty_str t ^ ">" | C.YV t -> "vec<" ^ gty_str t ^ ">"
  | C.YRef t -> "ref<" ^ gty_str t ^ ">" | C.YRaw _ -> "raw"

let prim_str (p : C.prim) : string =
  match p with
  | C.PUn _ -> "PUn" | C.PBin _ -> "PBin" | C.PCmp -> "PCmp" | C.PSortRows _ -> "PSortRows" | C.PSortPairs _ -> "PSortPairs"
  | C.PMergeRows _ -> "PMergeRows" | C.PMinusRows _ -> "PMinusRows" | C.PRowEq -> "PRowEq" | C.PArr -> "PArr"
  | C.PToList -> "PToList" | C.PLen -> "PLen" | C.PGet -> "PGet" | C.PRowEnc _ -> "PRowEnc" | C.PRowDec _ -> "PRowDec"
  | C.PInsRows _ -> "PInsRows" | C.PRowCmp _ -> "PRowCmp" | C.PBsearch _ -> "PBsearch" | C.PRBsearch _ -> "PRBsearch"
  | C.PTabEq _ -> "PTabEq" | C.PArith _ -> "PArith"

let rec ge_str (d : int) (e : C.ge) : string =
  let s = ge_str (d - 1) in
  if d <= 0 then "..." else
  match e with
  | C.XVar i -> Printf.sprintf "v%d" i | C.XGlob i -> Printf.sprintf "g%d" i | C.XConst _ -> "const"
  | C.XLet0 (a, b) -> "let(" ^ s a ^ "; " ^ s b ^ ")"
  | C.XWith (es, b) -> "with([" ^ String.concat "; " (List.map s es) ^ "]; " ^ s b ^ ")"
  | C.XIf0 (c, a, b) -> "if(" ^ s c ^ "; " ^ s a ^ "; " ^ s b ^ ")"
  | C.XTup es -> "tup(" ^ String.concat "; " (List.map s es) ^ ")"
  | C.XProj (n, i, a) -> Printf.sprintf "proj%d/%d(%s)" i n (s a)
  | C.XInl a -> "inl(" ^ s a ^ ")" | C.XInr a -> "inr(" ^ s a ^ ")"
  | C.XCase (a, l, r) -> "case(" ^ s a ^ "; " ^ s l ^ "; " ^ s r ^ ")"
  | C.XNil -> "nil" | C.XCons (h, t) -> "cons(" ^ s h ^ "; " ^ s t ^ ")"
  | C.XFoldR (l, i, b) -> "foldr(" ^ s l ^ "; " ^ s i ^ "; " ^ s b ^ ")"
  | C.XRange (lo, hi, i, b) -> "range(" ^ s lo ^ "; " ^ s hi ^ "; " ^ s i ^ "; " ^ s b ^ ")"
  | C.XWhile (n, st, c, b) -> "while(" ^ s n ^ "; " ^ s st ^ "; " ^ s c ^ "; " ^ s b ^ ")"
  | C.XGLet (a, b) -> "glet(" ^ s a ^ "; " ^ s b ^ ")"
  | C.XMatchL (l, n, c) -> "matchl(" ^ s l ^ "; " ^ s n ^ "; " ^ s c ^ ")"
  | C.XPrim (p, es) -> prim_str p ^ "(" ^ String.concat "; " (List.map s es) ^ ")"
  | C.XBail -> "bail"

(* every primitive instance asked for, with whether the bench library has it *)
let diag (p : C.prog) (g : C.gcode) : unit =
  let asked = ref [] in
  let lib = { C.pl_funcs = []; C.pl_inst = (fun pr ats ->
    let have = C.bench_lib.C.pl_inst pr ats <> None in
    asked := (pr, ats, have) :: !asked;
    match C.prim_rt pr ats with
    | Some rt -> Some (rt, { C.fn_params = []; C.fn_results = []; C.fn_locals = []; C.fn_body = [] })
    | None -> None) } in
  (match schemas p g.C.gc_rels, schemas p (g.C.gc_outs @ g.C.gc_states) with
   | Some ins, Some outs ->
       let r = C.compile_tick lib 0 g.C.gc_prog ins outs in
       Printf.eprintf "diag: with every primitive typed by prim_rt the compiler %s\n" (if r = None then "still refuses" else "accepts");
       List.iter (fun (pr, ats, have) ->
         Printf.eprintf "diag: %s %s [%s]\n" (if have then "have" else "MISSING") (prim_str pr) (String.concat "; " (List.map gty_str ats)))
         (List.rev !asked);
       (* the first definition the typing refuses *)
       let ds = g.C.gc_prog.C.gp_defs in
       let rec go gs i = function
         | [] -> Printf.eprintf "diag: every definition types; main: %s\n" (ge_str 6 g.C.gc_prog.C.gp_main)
         | d :: r ->
             (match C.cdefs lib (Big_int_Z.big_int_of_int 64) gs [d] { C.c_locals = List.init 64 (fun _ -> C.I32); C.c_data = []; C.c_insts = [] } with
              | Some ((gs', _), _) -> go gs' (i + 1) r
              | None -> Printf.eprintf "diag: definition %d refused: %s\n" i (ge_str 8 d))
       in
       let gs0 = List.mapi (fun k ts -> (C.YV (C.YRaw ts), 2 * k + 1)) ins in
       go gs0 0 ds
   | _ -> prerr_endline "diag: schemas")
