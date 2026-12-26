(* Security/data boundaries are documented in instance.mli. This module owns
   everything mutable for one program: carried facts, Wasm bindings, quotas,
   database, request sequence and failure state. Never call Server.run_tick:
   its process-global effects and exit-on-quota behavior belong to ol run. *)
open Oc_core

type identity = { tenant : string; deployment : string }
type t = {
  identity : identity;
  program : Elab.program;
  context : Gir_hook.context;
  bounds : Server.sbox;
  mutable current : Server.Cur.t;
  mutable store : Storage.t option;
  mutable last_rid : int;
  mutable stopped : bool;
}

let identity t = t.identity
let next_rid t = t.last_rid + 1
(* [Server.admit_event]'s limits hold here too, whether or not the host asked
   [refused] first: an event past them gives no facts at all. *)
let refused event = match Server.admit_event event with Ok _ -> None | Error why -> Some why
let event_inputs t event =
  match Server.admit_event event with
  | Ok event -> Olart.event_facts t.program.prog.decls (Server.schema t.program) event
  | Error _ -> []
let stopped t = t.stopped
let refuse s = invalid_arg ("OL instance: " ^ s)

(* any number of times: a tick that fails closes its instance, and so may the
   host that evicts it afterwards *)
let close t =
  t.stopped <- true;
  let store = t.store in
  t.store <- None;
  Option.iter Storage.close store;
  Gir_hook.close_context t.context

let create ~initialize ?db_path ?admitted_bounds ~identity ~limits:l ~tick_limit p =
  if not !Elab.sandbox || !Server.dev_mode then refuse "requires a sandbox host";
  let non_stored_contracts =
    List.exists (fun (r, _) -> not (List.mem_assoc r p.Elab.stored)) p.Elab.contracts
  in
  if p.Elab.externs <> [] || p.widgets <> [] || non_stored_contracts || p.client_file <> None then
    refuse "native effects, network contracts and browser connections are outside this instance host";
  if p.keys <> [] || p.answers <> [] || p.div_report <> [] then refuse "program must pass strict admission";
  if Sys.getenv_opt "OL_IVM" = Some "1" then refuse "OL_IVM is outside the sandbox cost model";
  if identity.tenant = "" || identity.deployment = "" then refuse "explicit tenant and deployment required";
  let bounds = match admitted_bounds with Some b -> b | None -> Server.prepare_sandbox p l tick_limit in
  let cp=bounds.Server.sb_cp and keys=bounds.sb_keys and lims=bounds.sb_lims and caps=bounds.sb_caps and sg=bounds.sb_sg in
  if Big_int_Z.gt_big_int bounds.sb_w (Big_int_Z.big_int_of_int tick_limit) then refuse "tick cost exceeds admission budget";
  let store, facts, last_rid, fresh = match db_path with
    | None -> None, p.init, Server.first_rid (), false
    | Some path ->
        Server.migrate p path;
        let s, facts, rid, fresh = Storage.open_db path p in
        Some s, (if fresh then p.init else facts), (if fresh then Server.first_rid () else rid), fresh in
  let context = Gir_hook.context () in
  try
    (* The proofs and the incremental path are about a sorted state
       (Termination.tick_state_sorted; CostIncr.ist_start refuses any other).
       The database returns facts table by table, so put them in that order,
       as Server.load_state does. Without this an instance holding facts in
       more than one relation could never wake again. *)
    let facts = add_facts facts [] in
    if not (List.for_all (has_role p.prog.decls State) facts) ||
       not (db_okb p.prog.decls facts && inv_check p.props facts facts) ||
       not (List.for_all (fun (r,ks) -> key_check facts r ks) p.state_keys) ||
       not (state_okb cp keys lims caps sg facts) then refuse "stored state violates admitted boundaries";
    let current = Gir_hook.with_context context (fun () ->
      initialize ();
      Server.Cur.make ~ids:false ~gen:(Some KH) max_int p.prog
        (Server.viewers p) (Server.state_keys p) facts) in
    if Server.Cur.gen current = None then refuse "program has no compiled Wasm tick";
    if fresh then Option.iter (fun s -> Storage.write_all s facts ~last_rid) store;
    { identity; program=p; context; current; store; last_rid; stopped=false;
      bounds }
  with e -> Option.iter Storage.close store; Gir_hook.close_context context; raise e

let tick t ~rid inputs =
  if t.stopped then Error "instance is stopped"
  else if rid <= t.last_rid then Error "request sequence must increase"
  else Gir_hook.with_context t.context (fun () ->
    let b = t.bounds in
    let stop message = close t; Error message in
    (* nothing has run yet: an input these checks refuse, or raise on, is
       refused and leaves the instance as it was *)
    let refused =
      try
        if Olart.input_error t.program.input_contracts t.program.input_keys inputs <> None then Some "invalid input contract"
        else if List.exists (fun (r, _) -> List.mem_assoc r t.program.stored) inputs then
          Some "stored migration inputs are only populated during database migration"
        else if not (inputs_okb b.sb_cp b.sb_keys b.sb_lims b.sb_sg inputs) then Some "input exceeds sandbox quota"
        else if not (Server.Cur.fast t.current inputs) then Some "input is outside bounded incremental evaluation"
        else None
      with _ -> Some "input could not be checked"
    in
    match refused with
    | Some why -> Error why
    | None ->
      try
        Option.iter (fun s -> Storage.reserve s rid) t.store;
        match Server.Cur.tick ~compiled_only:true t.current inputs with
        | None -> stop "instance Wasm execution failed"
        | Some (step, out) ->
          let after = Server.Cur.db (Server.Cur.next step) in
          if not (commit_okb b.sb_cp b.sb_keys b.sb_lims b.sb_caps b.sb_sg after (Server.Cur.adds step)) then
            stop "instance state quota exceeded"
          else if Server.violations_step t.program inputs step out <> [] then stop "instance outcome violated"
          else begin
            Option.iter (fun s -> ignore (Storage.write_delta s ~dels:(Server.Cur.dels step)
              ~adds:(Server.Cur.adds step) ~last_rid:rid)) t.store;
            t.current <- Server.Cur.next step;
            t.last_rid <- rid;
            Ok out
          end
      with _ -> stop "instance failed before committing a response")
