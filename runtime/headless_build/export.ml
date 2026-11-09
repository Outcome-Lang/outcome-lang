module C=Oc_core
type bundle={
  program:C.prog;initial:C.db;schema:C.schema;
  inputs:C.rel list;outputs:C.rel list;states:C.rel list;parts:(string*string)list;
  input_contracts:C.props;input_keys:(string * int list) list;
} [@@warning "-69"]
let read path=let ch=open_in_bin path in Fun.protect ~finally:(fun()->close_in ch)(fun()->really_input_string ch(in_channel_length ch))
let write path value=let ch=open_out_bin path in Fun.protect ~finally:(fun()->close_out ch)(fun()->output_string ch value)
let ()=
  let source=Sys.argv.(1)and target=Sys.argv.(2)in
  let p=Elab.compile ~file:source(read source)in
  let specialized=Closed.program p.Elab.prog in
  let gen p=match C.gen 1000000 p with Some x->x|None->failwith"GIR generation failed"in
  let base=gen specialized in
  let directory=Filename.dirname target and folder=Filename.basename target^".parts"in
  let part_dir=Filename.concat directory folder in
  if not(Sys.file_exists part_dir)then Unix.mkdir part_dir 0o755;
  let cache=Filename.concat directory"cache"in
  let scenarios=Partial.scenarios specialized in
  let parts=List.mapi(fun index(kind,reply)->
    let residual=Partial.residual specialized kind reply in
    let generated=gen residual in
    if generated.C.gc_rels<>base.C.gc_rels||generated.C.gc_outs<>base.C.gc_outs||generated.C.gc_states<>base.C.gc_states then
      failwith"specialization changed schemas";
    let wasm,_,_=match Girwasm.tick_module p.Elab.prog generated with Ok x->x|Error e->failwith e in
    let key=Partial.key kind reply in
    let name=Digest.to_hex(Digest.string wasm)^".wasm"in
    write(Filename.concat part_dir name)wasm;
    (match Wasmrt.compile ~cache_dir:cache wasm with Ok _->()|Error e->failwith(key^": "^e));
    Printf.eprintf"headless export: %d/%d %s %s (%d bytes; %.2fs CPU)\n%!"(index+1)(List.length scenarios)
      kind(Option.value reply ~default:"")(String.length wasm)(Sys.time());
    Gc.full_major();key,Filename.concat folder name)scenarios in
  let bundle={program=Share.program p.Elab.prog;initial=p.Elab.init;
    schema={C.msgs=p.Elab.msgs_in;exts=p.Elab.exts;contract=p.Elab.contracts;jsons=p.Elab.jsons};
    inputs=base.C.gc_rels;outputs=base.C.gc_outs;states=base.C.gc_states;parts;
    input_contracts=p.Elab.input_contracts;input_keys=p.Elab.input_keys}in
  write(target^".bundle")("OLHEADLESS2\n"^Marshal.to_string bundle[]);
  Printf.printf"exported %s: %d event modules\n%!"target(List.length parts)

