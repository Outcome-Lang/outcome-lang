module C = Oc_core
let vi n = C.VInt (Zint.z_of_int n)
let vs s = C.VStr s
let source = {|
enum screen = Home | Project(id: int).
input ev(rid: int, n: int, s: str).
state selection(shows: screen, title: str)
init selection(Home, "initial").
state history(xs: list<(int, str)>)
init history(nil<(int, str)>).
next selection(if n < 0 then Home else Project(n), upper(s)) :- ev(_, n, s).
next selection(v, s) :- selection(v, s), not ev(_, _, _).
next history((n, s) :: xs) :- history(xs), ev(_, n, s).
next history(xs) :- history(xs), not ev(_, _, _).
output result(rid: int, text: str, same: bool).
result(rid, slice_chars(upper(s), n, 3), v == Project(n)) :- ev(rid, n, s), selection(v, _).
|}
let required name = function Some x -> x | None -> failwith (name ^ " refused")
let local_checks () =
  let open C in
  let z = Zint.z_of_int in
  let constant n = IConst (I32,z n) in
  let temp_types = List.init 400 (fun k -> if k mod 3=0 then I64 else I32) in
  let temporaries = List.concat (List.mapi (fun k t ->
    let local = k+3 in
    [ILocalGet 1;constant (k+1);IBin(I32,BMul0)] @
    (if t=I64 then [IExtendS] else []) @ [ILocalSet local;ILocalGet 2;ILocalGet local] @
    (if t=I64 then [IWrap] else []) @ [IBin(I32,BAdd0);ILocalSet 2]) temp_types) in
  let original = {fn_params=[I32];fn_results=[I32];fn_locals=[I32;I32] @ temp_types @ [I32;I32];
    fn_body=[ILocalGet 0;ILocalSet 1;IBlock(None,[ILoop(None,
      [ILocalGet 1;constant 0;IRel(I32,RLeS);IBrIf 1] @ temporaries @
      [ILocalGet 1;constant 1;IBin(I32,BAnd);IIf0(None,[ILocalGet 1;ILocalSet 403],[]);
       ILocalGet 2;ILocalGet 403;IBin(I32,BAdd0);ILocalSet 2;
       ILocalGet 1;constant 1;IBin(I32,BSub);ILocalSet 1;IBr 0])]);
      ILocalGet 2;ILocalGet 404;IBin(I32,BAdd0)]} in
  let compact = Girwasm.Local_alloc.compact ~threshold:0 original in
  if List.length compact.fn_locals >= 20 then failwith "local reuse did not compact temporaries";
  let m = {wm_funcs=[original;compact];wm_globals=[];wm_mem_min=z 1;wm_mem_max=None;wm_data=[];
    wm_exports=["memory",EMem;"original",EFunc 0;"compact",EFunc 1]} in
  let bytes = required "local test encoding" (encode0 m) |> List.to_seq |> String.of_seq in
  let ok = function Ok x -> x | Error e -> failwith e in
  let inst = ok (Wasmrt.instantiate (ok (Wasmrt.compile bytes))) in
  let a = ok (Wasmrt.func inst "original" "i:i") and b = ok (Wasmrt.func inst "compact" "i:i") in
  List.iter (fun n ->
    let a = required "original locals" (Wasmrt.call a [|n|]) in
    let b = required "compact locals" (Wasmrt.call b [|n|]) in
    if a <> b then failwith "local reuse changed loop/branch/zero semantics") [-3;0;1;2;3;5;11];
  Printf.printf "desktop_wasm: %d locals reduced to %d; loop, branch, mixed types and initial zeros agree\n%!"
    (List.length original.fn_locals) (List.length compact.fn_locals)
let compiler_checks prog =
  let module F = Girwasm.Generated_codegen in
  let g = required "ordinary generator" (C.gen 100000 prog) in
  let ins = required "schemas" (Girwasm.schemas prog g.C.gc_rels) in
  let (gs,_),c = C.in_globals 0 ins {C.c_locals=[C.I32];c_data=[];c_insts=[]} in
  let gs = ref gs and state = ref c in
  List.iter (fun d ->
    let original = C.cexp0 Girwasm.blib (Zint.z_of_int 4096) !gs [] d !state in
    let fast = F.cexp0 Girwasm.blib (Zint.z_of_int 4096) !gs [] d (F.of_core !state)
      |> Option.map (fun (result,c) -> result,F.to_core c) in
    if original <> fast then failwith "fast compiler differs from extracted compiler";
    let (ty,_),c = required "expression compiler" original in
    let k,c = C.fresh0 ty c in
    gs := !gs @ [ty,k]; state := c) g.C.gc_prog.C.gp_defs;
  print_endline "desktop_wasm: fast compiler instructions and state match extraction"

let wide_definition_checks () =
  let open C in
  let ok = function Ok x -> x | Error e -> failwith e in
  let check n =
    (* Each input vector supplies two Wasm arguments (address and length). *)
    let names = List.init n (fun i -> "input" ^ string_of_int i) in
    let decl rrole rname = { rname; rrole; rcols=[TList TInt] } in
    let prog = { decls=decl Output "out" :: List.map (decl Input) names; strata=[]; next_rules=[] } in
    let captures = XTup (List.init n (fun i -> XGlob i)) in
    let last = XProj (n, n-1, captures) in
    let gp = { gp_defs=[last]; gp_main=XTup [XGlob n] } in
    let g = { gc_prog=gp; gc_rels=names; gc_outs=["out"]; gc_states=[] } in
    let bytes, ins, outs = ok (Girwasm.tick_module prog g) in
    let instance = ok (Wasmrt.instantiate (ok (Wasmrt.compile bytes))) in
    let tick = ok (Girwasm.tick_fn instance ins outs) in
    let rows = [[VCons (vi n, VNil)]] in
    let inputs = List.init n (fun i -> if i = n-1 then rows else []) in
    if tick inputs <> Some [rows] then failwith "wide definition lost its last input"
  in
  List.iter check [500; 501]

let codec_checks () =
  let module W = Wasmio.Structured in
  let schema = [[C.TSum (C.TUnit,C.TProd (C.TBool,C.TList (C.TProd (C.TStr,C.TInt))))]] in
  let codec = W.prepare schema in
  let random = Random.State.make [|1907|] in
  for trial = 0 to 499 do
    let rows = List.init (Random.State.int random 5) (fun _ ->
      if Random.State.bool random then [C.VInl C.VUnit] else
      let xs = List.init (Random.State.int random 30) (fun _ ->
        C.VPair (vs (String.init (Random.State.int random 50) (fun _ -> Char.chr (Random.State.int random 256))),
          vi (Random.State.int random 10000-5000))) in
      [C.VInr (C.VPair (C.VBool (Random.State.bool random),
        List.fold_right (fun x xs -> C.VCons (x,xs)) xs C.VNil))]) in
    let facts = [rows] and base = trial mod 17 in
    let size = W.image_size codec facts in
    let view = Bigarray.Array1.create Bigarray.char Bigarray.c_layout (base+size+8) in
    Bigarray.Array1.fill view '\127';
    if not (W.write_image codec view base size facts) || W.decode codec view base <> Some facts then
      failwith "structured codec round trip";
    for n = 0 to base-1 do if view.{n} <> '\127' then failwith "codec prefix overwrite" done;
    for n = base+size to Bigarray.Array1.dim view-1 do if view.{n} <> '\127' then failwith "codec suffix overwrite" done
  done;
  let codec = W.prepare [[C.TList C.TInt]] in
  let facts = [[[C.VCons (vi 1,C.VNil)]]] in
  let size = W.image_size codec facts in
  let view = Bigarray.Array1.create Bigarray.char Bigarray.c_layout size in
  if not (W.write_image codec view 0 size facts) then failwith "cycle fixture";
  (* Header -> row at 8 -> list cell at 16. Make the cell point to itself. *)
  view.{16} <- Char.chr 16;
  if W.decode codec view 0 <> None then failwith "cyclic list accepted";
  print_endline "desktop_wasm: 500 structured codec round trips and cycle rejection passed"

let packaged_checks dir =
  let p = Elab.compile source in
  let prog = p.Elab.prog and seed = C.add_facts p.Elab.init [] in
  Desktop_engine.export dir 100000 prog;
  Desktop_engine.warm dir 100000 prog;
  (match Desktop_engine.warm ~incremental:true dir 100000 prog with
   | () -> failwith "legacy module passed incremental package check"
   | exception Failure msg when msg = "expected an incremental desktop Wasm module" -> ());
  Desktop_engine.export ~incremental:true dir 100000 prog;
  Desktop_engine.warm ~incremental:true dir 100000 prog;
  Desktop_engine.mode := Desktop_engine.Check;
  Desktop_engine.module_dir := Some dir;
  let first = Desktop_engine.create 100000 prog seed in
  let tick engine n = required "packaged incremental tick"
    (Desktop_engine.tick engine ["ev", [vi n; vi n; vs "updated"]]) in
  let (((next,_),_),_) = tick first 1 in
  ignore (tick next 2);
  ignore (tick first 3)

let packaged_process () =
  (* A separate host owns the mapped native cache files until it exits. *)
  let dir = Filename.temp_dir "ol-desktop-" "" in
  let rec remove path =
    if Sys.is_directory path then begin
      Array.iter (fun f -> remove (Filename.concat path f)) (Sys.readdir path);
      Unix.rmdir path
    end else Sys.remove path in
  Fun.protect ~finally:(fun () -> remove dir) (fun () ->
    let exe = Sys.executable_name in
    let pid = Unix.create_process exe [|exe; "--test-package"; dir|] Unix.stdin Unix.stdout Unix.stderr in
    if snd (Unix.waitpid [] pid) <> Unix.WEXITED 0 then failwith "desktop package check failed")

let () =
  if not Wasmrt.available then (print_endline "desktop_wasm: skipped (build with Wasmtime)"; exit 0);
  (match Sys.argv with [|_; "--test-package"; dir|] -> packaged_checks dir; exit 0 | _ -> ());
  local_checks ();
  wide_definition_checks ();
  codec_checks ();
  Desktop_engine.mode := Desktop_engine.Check;
  let p = Elab.compile source in
  compiler_checks p.Elab.prog;
  let seed = C.add_facts p.Elab.init [] in
  List.iter (fun reclaim ->
    Unix.putenv "OL_WASM_RECLAIM" reclaim;
    Unix.putenv "OL_WASM_GAP" "";
    let engines = Array.init 2 (fun _ -> Desktop_engine.create 100000 p.Elab.prog seed) in
    let texts = [| ""; "abcXYZ"; "\000aZ\255"; "éλ😀text"; "\128\128a\128b" |] in
    for n = 0 to 79 do
      let slot = n mod 2 in
      let old = engines.(slot) in
      let inputs = ["ev",[vi n;vi (n mod 9-3);vs texts.(n mod Array.length texts)]] in
      let (((next,_),_),_) = required "structured tick" (Desktop_engine.tick old inputs) in
      if n mod 5 = 0 then begin
        (* Discard a speculative tick and compute from the original snapshot. *)
        ignore (required "discarded tick" (Desktop_engine.tick next inputs));
        let (((same,_),_),_) = required "rollback tick" (Desktop_engine.tick old inputs) in
        if not (C.db_eqb next.Desktop_engine.ist_db same.Desktop_engine.ist_db) then failwith "rollback changed state"
      end;
      engines.(slot) <- next;
      ignore (required "no-input page tick" (Desktop_engine.tick next []))
    done;
    Printf.printf "desktop_wasm: nested state, strings, enums, two instances, rollback, reclaim=%s agree\n%!" reclaim
  ) ["0"; "4194304"; ""];
  packaged_process ();
  print_endline "desktop_wasm: checks passed"
