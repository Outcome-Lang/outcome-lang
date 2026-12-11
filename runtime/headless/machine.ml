(* Generic bounded OL/Wasm runner. No application protocol or policy. *)
module C = Oc_core
let ok = function Ok x->x|Error e->failwith e
let need msg = function Some x->x|None->failwith msg
let vint n=C.VInt(Big_int_Z.big_int_of_int n)
let string=function C.VStr s->s|_->invalid_arg "expected string"
let integer=function C.VInt n->Big_int_Z.int_of_big_int n|_->invalid_arg "expected integer"
type executable={key:string;instance:Wasmrt.inst;tick:C.value list list list->C.value list list list option}
type t={bundle:Bundle.t;directory:string;mutable active:executable option;
        mutable state:C.db;mutable rid:int;mutable steps:int;mutable memory_peak:int}
(* Read through the proved codec (Bundle.of_cd); a bundle from an older
   exporter is refused: export it again. *)
let load path : Bundle.t=
  let bytes=Common.read_file ~limit:16777216 path in
  try Bundle.of_cd (Cdio.parse ~magic:Bundle.magic ~what:"headless bundle" bytes)
  with Cdio.Bad msg -> failwith ("unsupported headless bundle ("^msg^"); export it again")
let create path =
  let bundle=load path in
  {bundle;directory=Filename.dirname path;active=None;state=C.add_facts bundle.initial [];rid=0;steps=0;memory_peak=0}
let safe_part_path directory part =
  let has_bad =
    part = "" || part = "." || part = ".."
    || String.contains part '\000'
    || String.contains part '/'
    || String.contains part '\\' in
  Common.check (not has_bad) ("invalid bundle part path: " ^ part);
  let full = Filename.concat directory part in
  let st = try Unix.lstat full with Unix.Unix_error _ -> failwith ("missing bundle part: " ^ part) in
  Common.check (st.Unix.st_kind = Unix.S_REG) ("bundle part must be a regular file: " ^ part);
  full

let executable t kind event =
  let key=if kind="host_result"then
    match List.assoc_opt "host_result_raw" event with Some(C.VStr id::_)->kind^"\000"^id|_->invalid_arg"missing result id"
    else kind in
  let part=need("unhandled event "^kind)(List.assoc_opt key t.bundle.parts)in
  match t.active with Some active when active.key=part->active|_->
  t.active<-None;Gc.full_major();
  let wasm=Common.read_file ~limit:16777216(safe_part_path t.directory part)in
  (* Never deserialize untrusted .cwasm machine code from the bundle directory;
     only use an explicitly configured operator cache directory. *)
  let cache_dir=match Sys.getenv_opt "OL_HOST_CACHE" with Some d when d <> "" -> Some d | _ -> None in
  let compiled=ok(Wasmrt.compile ?cache_dir wasm)in
  let instance=ok(Wasmrt.instantiate ~max_memory:16777216 ~timeout_ms:5000 compiled)in
  let ins=need"input schemas"(Codec.schemas t.bundle.program t.bundle.inputs)
  and outs=need"output schemas"(Codec.schemas t.bundle.program(t.bundle.outputs@t.bundle.states))in
  let active={key=part;instance;tick=ok(Codec.tick_fn instance ins outs)}in t.active<-Some active;active
let step t kind event =
  t.rid<-t.rid+1;t.steps<-t.steps+1;
  Common.check(t.rid<=1000000000) "event limit";
  let rid=vint t.rid in
  let facts=("tick",[rid])::("host_event",[rid;C.VStr kind])::List.map(fun(n,vs)->n,rid::vs) event in
  Common.check(List.for_all(C.input_ok t.bundle.program.C.decls)facts)"invalid input fact";
  Common.check(C.input_contracts_ok (t.bundle.input_contracts @ t.bundle.schema.C.contract) t.bundle.input_keys facts) "input contract failed";
  let inputs=C.add_facts facts [] in
  let all=C.add_facts inputs t.state in
  let tables=List.map(fun rel->List.filter_map(fun(r,vs)->if r=rel then Some vs else None) all) t.bundle.inputs in
  let active=executable t kind event in
  let rows=match active.tick tables with Some rows->rows|None->
    failwith(Printf.sprintf "Wasm failed at event %d (%s); no effects released: %s"t.rid kind(Wasmrt.last_error()))in
  t.memory_peak<-max t.memory_peak(Wasmrt.mem_size active.instance);
  let rows=List.concat(List.map2(fun r vs->List.map(fun v->r,v)vs)(t.bundle.outputs@t.bundle.states) rows) in
  let select names=C.add_facts(List.filter(fun(r,_)->List.mem r names)rows)[] in
  let state=select t.bundle.states and outputs=select t.bundle.outputs in
  let refstate,refout=need "reference evaluator failed"(C.tick 1000000 t.bundle.program t.state inputs) in
  Common.check(C.db_eqb state refstate && C.db_eqb outputs refout) "Wasm/reference disagreement; no effects released";
  Common.check(List.length state<=4096 && List.length outputs<=128) "fact count limit";
  t.state<-state;outputs
