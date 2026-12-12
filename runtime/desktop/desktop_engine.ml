(* One engine per app/terminal, one compiled module per program. Speculative
   page ticks may be discarded: the next tick reloads its requested snapshot
   when the instance's state differs. Traps invalidate it, never fall back. *)
module C = Oc_core
type mode = Native | Wasm | Check
let mode = ref (match Sys.getenv_opt "OL_DESKTOP_BACKEND" with
  | Some "wasm" -> Wasm | Some "check" -> Check
  | Some "native" | None -> Native
  | Some x -> failwith ("unknown OL_DESKTOP_BACKEND: " ^ x))
type blueprint = {
  inputs : C.rel list; states : C.rel list; outputs : C.rel list;
  instantiate : unit -> (Girwasm.carried, string) result;
}
let programs : (C.prog * int * blueprint) list ref = ref []
let clear_programs () = programs := []
let require = function Ok x -> x | Error e -> failwith ("desktop WASM: " ^ e)
let module_dir = ref (Sys.getenv_opt "OL_DESKTOP_WASM_DIR")
let key fuel prog = Digest.to_hex (Digest.string (Marshal.to_string (fuel,prog) [Marshal.No_sharing]))
let module_path dir fuel prog = Filename.concat dir (key fuel prog ^ ".wasm")
(* Native .cwasm caches hold unverified machine code: never auto-load them
   from an untrusted bundle directory unless explicitly opted in. Keep caches
   in a user-private directory instead. *)
let private_cache_dir () =
  match Sys.getenv_opt "OL_DESKTOP_WASM_CACHE" with
  | Some "" -> None
  | Some d -> Some d
  | None ->
      let base =
        if Sys.win32 then Sys.getenv_opt "LOCALAPPDATA"
        else match Sys.getenv_opt "XDG_CACHE_HOME" with
          | Some d when d <> "" -> Some d
          | _ -> Option.map (fun h -> Filename.concat h ".cache") (Sys.getenv_opt "HOME") in
      Option.map (fun b ->
        let parent = Filename.concat b "outcome-lang" in
        (try Unix.mkdir parent 0o700 with Unix.Unix_error _ -> ());
        Filename.concat parent ("wasm-native-" ^ Sys.os_type)) base

let cache_dir dir =
  if Sys.getenv_opt "OL_DESKTOP_TRUST_BUNDLE_CACHE" = Some "1" then
    Some (Filename.concat dir (".native-" ^ Sys.os_type))
  else private_cache_dir ()
let configure app_file =
  let dir = app_file ^ ".wasm" in
  if !module_dir = None && Sys.file_exists dir then module_dir := Some dir;
  if Sys.getenv_opt "OL_DESKTOP_BACKEND" = None && !module_dir <> None then mode := Wasm
let generate fuel prog = match C.genh_checked fuel prog with
  | Some k -> k | None -> failwith "desktop WASM: generator refused program"
let incremental_bytes fuel prog =
  if Girwasm.proved_only then failwith "incremental desktop packaging requires the mixed Wasm backend";
  let k, (bytes, ins, stores, rows), adapter, _ = require (Girwasm.desktop_delta_module prog fuel) in
  let layout = match adapter with
    | None -> None
    | Some (Girwasm.Extrema s | Girwasm.Access (s,_)) -> Some s
    | Some (Girwasm.Symbols _) -> failwith "unexpected symbol adapter in desktop package" in
  Desktop_bundle.embed (key fuel prog)
    {inputs=k.C.gk_rels; states=k.C.gk_states; outputs=k.C.gk_outs; ins; stores; rows; layout} bytes

let export ?(incremental=false) dir fuel prog =
  let bytes = if incremental then incremental_bytes fuel prog else
    let bytes,_,_,_ = require (Girwasm.carried_module prog (generate fuel prog)) in bytes in
  if not (Sys.file_exists dir) then Unix.mkdir dir 0o755;
  let m = require (Wasmrt.compile ?cache_dir:(cache_dir dir) bytes) in
  ignore (require (Wasmrt.instantiate m));
  let path = module_path dir fuel prog in
  let temp, oc = Filename.open_temp_file ~temp_dir:dir ~perms:0o644 ~mode:[Open_binary] "desktop" ".tmp" in
  (try output_string oc bytes; close_out oc; Unix.rename temp path
   with e -> close_out_noerr oc; (try Sys.remove temp with Sys_error _ -> ()); raise e);
  Printf.printf "wrote %s (%d bytes)\n%!" path (String.length bytes)
let legacy_layout prog =
  (* These are exactly genh's relation lists, without constructing its IR at
     launch. The filename binds the module to this program and fuel. *)
  let inputs = C.rsort (List.map (fun d -> d.C.rname) prog.C.decls) in
  let states = C.states_of prog in
  let outputs = List.filter (fun r -> C.grole_of prog.C.decls r = Some C.Output) inputs in
  let schema rs = match Girwasm.schemas prog rs with Some s -> s
    | None -> failwith "desktop WASM: missing relation schema" in
  let ins = schema inputs and sts = schema states in
  let rows = schema outputs @ sts @ sts in
  if Girwasm.proved_only && Wasmio.Structured.structured rows then
    failwith "desktop WASM: structured modules require the mixed backend";
  {Desktop_bundle.inputs; states; outputs; ins; stores=sts; rows; layout=None}

let load ?(incremental=false) ?cache_dir:explicit_cache dir fuel prog =
  let id = key fuel prog in
  In_channel.with_open_bin (Filename.concat dir (id ^ ".wasm")) (fun ic ->
    let t = match Desktop_bundle.read id ic with
      | Some t when not Girwasm.proved_only -> t
      | Some _ -> failwith "incremental desktop package requires the mixed Wasm backend"
      | None when incremental -> failwith "expected an incremental desktop Wasm module"
      | None -> legacy_layout prog in
    let cd = match explicit_cache with Some _ -> explicit_cache | None -> cache_dir dir in
    let m = require (Wasmrt.compile_channel ?cache_dir:cd ic) in
    let instantiate () =
      Result.map (fun instance -> match t.layout with None -> instance | Some s -> Girwasm.store_carried s instance)
        (Girwasm.instantiate_carried (m,t.ins,t.stores,t.rows)) in
    {inputs=t.inputs; states=t.states; outputs=t.outputs; instantiate})
(* Build-time preparation (`ol-wasm --prepare`): populate the bundle's
   .native-<os> cache directory alongside the .wasm files for release
   packaging. Runtime loading (`load` without explicit cache_dir) still uses
   [private_cache_dir] unless OL_DESKTOP_TRUST_BUNDLE_CACHE=1. *)
let warm ?(incremental=false) dir fuel prog =
  let bundle_cache = Filename.concat dir (".native-" ^ Sys.os_type) in
  ignore (require ((load ~incremental ~cache_dir:bundle_cache dir fuel prog).instantiate ()))
let prepare fuel prog =
  match List.find_opt (fun (p,f,_) -> p == prog && f = fuel) !programs with
  | Some (_,_,b) -> b
  | None ->
      let b = match !module_dir with
        | Some dir -> load dir fuel prog
        | None ->
            let ((k, _, _, _) as prepared) = require (
              if Girwasm.skip_on then Girwasm.prepare_server prog fuel
              else Girwasm.prepare_carried prog (generate fuel prog)) in
            { inputs=k.C.gk_rels; states=k.C.gk_states; outputs=k.C.gk_outs;
              instantiate=(fun () -> Girwasm.instantiate_prepared prepared) } in
      programs := (prog,fuel,b) :: !programs;
      b
let preload fuel prog = if !mode <> Native then ignore (prepare fuel prog)
type context = { plan : blueprint; instance : Girwasm.carried;
  mutable loaded : C.db option; mutable tables : Obj.t list }
type t = { ist_db : C.db; prog : C.prog; fuel : int;
  native : C.ist option; wasm : context option }
let create fuel prog state =
  match !mode with
  | Native -> { ist_db=state; prog; fuel; native=Some (C.ist_new fuel prog state); wasm=None }
  | Wasm | Check ->
      let plan = prepare fuel prog in
      let ctx = {plan; instance=require (plan.instantiate ()); loaded=None; tables=[]} in
      { ist_db=state; prog; fuel; native=None; wasm=Some ctx }
let release t =
  match t.wasm with
  | Some ctx -> ctx.instance.release (); ctx.loaded <- None; ctx.tables <- []
  | None -> ()
let tick t inputs =
  match t.native, t.wasm with
  | Some native, _ ->
      Option.map (fun (((i,a),d),o) ->
        (({t with native=Some i; ist_db=C.ist_db i},a),d),o) (C.ist_tick native inputs)
  | _, Some ctx ->
      if not (C.db_okb t.prog.C.decls inputs) then None else
      let ready = match ctx.loaded with
        | Some state when state == t.ist_db || C.db_eqb state t.ist_db -> true
        | _ ->
            match ctx.instance.load (C.split_rels ctx.plan.states t.ist_db) with
            | Some tables -> ctx.tables <- tables; ctx.loaded <- Some t.ist_db; true
            | None -> false in
      if not ready then (ctx.loaded <- None; None) else
      (match ctx.instance.step (C.split_rels ctx.plan.inputs (C.norm inputs)) ctx.tables with
       | None -> ctx.loaded <- None; None
       | Some (rows,tables) ->
           let count = List.length ctx.plan.outputs and states = List.length ctx.plan.states in
           let take n = List.filteri (fun k _ -> k < n) in
           let drop n = List.filteri (fun k _ -> k >= n) in
           let out = C.facts_of ctx.plan.outputs (take count rows) in
           let adds = C.facts_of ctx.plan.states (take states (drop count rows)) in
           let dels = C.facts_of ctx.plan.states (drop (count+states) rows) in
           let state = if adds=[] && dels=[] then t.ist_db else C.apply_delta t.ist_db adds dels in
           if !mode = Check then begin
             let actual = Option.map (C.facts_of ctx.plan.states) (ctx.instance.dump tables) in
             match C.tick t.fuel t.prog t.ist_db inputs, actual with
             | Some (reference, outputs), Some actual when C.db_eqb reference state &&
                 C.db_eqb outputs out && C.db_eqb actual state -> ()
             | _ -> ctx.loaded <- None; failwith "desktop WASM differs from the native reference"
           end;
           if ctx.instance.bloated () then begin
             ctx.instance.release ();
             ctx.loaded <- None;
             ctx.tables <- []
           end else begin
             ctx.tables <- tables;
             ctx.loaded <- Some state
           end;
           Some ((({t with ist_db=state},adds),dels),out))
  | _ -> assert false
