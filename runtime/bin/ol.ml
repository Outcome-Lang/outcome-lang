(* ol: the outcome-lang compiler and web runtime.

     ol check FILE [--strict] [--fix] [--stopgap] [--fresh] [--sandbox] [--deterministic] [--show-core] [--report] [--bounds] [--tick-bound]
     ol check FILE --sandbox --strict --admission [LIMITS] [--memory-mib N]
                                      everything the HTTP sandbox host requires of FILE (the tick bound
                                      under the limits, HTTP-only inputs and outputs, a Wasm module that
                                      starts within the memory ceiling); prints the deployment claim
                                      (program/contract digest, tick cost, memory) to submit with FILE
                   [--check-budget N] [--proof-secs S]
                                      compile and run the verified checker
     ol run FILE [--port N] [--db F.sqlite] [--strict] [--sandbox] [--check-budget N]
                                      serve FILE over HTTP; state persists in SQLite
     ol run FILE --dev [...]          serve FILE at once, unproved, and prove it in the
                                      background; reload when FILE (or its client) changes;
                                      dev tools (tick history, why, time travel) at /_ol/debug
     ol run FILE ... --record LOG     also record every event to LOG
     ol run FILE ... --metrics        GET /_ol/metrics (Prometheus text), to clients on this machine
     ol gen ts FILE [OUT.ts]          a typed TypeScript client for the server FILE
     ol gen wasm FILE [OUT.wasm]      the Wasm backend's module of FILE's tick (OL_GEN=1 ol run FILE runs it)
                                      also writes OUT.wasm.olcert for independent verification
     ol verify OUT.wasm               verify its certificate without the OL source
     ol run FILE ... --workers N      run up to N ticks at once (default: the cores, at most 8;
                                      1: one at a time, as in dev mode); see theories/Parallel.v
     ol run FILE ... --remote-workers HOST:PORT,... --worker-key KEY
                                      also hand ticks of each batch to remote workers
     ol worker FILE --worker-key KEY [--listen [HOST:]PORT] [--workers N]
                                      compute ticks for a server of FILE (loopback unless
                                      HOST is given); only a server holding KEY gets in
     ol replay FILE LOG [--against OLD.ol]
                                      run LOG's events through FILE again (and OLD.ol, comparing)

   --strict rejects a program with any outcome that is not proved (a
   [checked key ...] or [checked answers ...] the compiler could not prove).
   --check-budget N gives the checker's case splitter N steps per proof
   (default 1000000); a proof that runs out says so ("gave up").
   --proof-secs S gives each proof, and each search for an example of a failed
   one, S seconds of wall-clock time (default 60, or OL_PROOF_SECS; 0: no
   limit); running out is not proved, and says so.
   --deterministic drops every time limit (the one above, and the CPU limit
   of the search for eventually certificates, OL_LIVE_SECS): only step
   budgets bound the proofs, so the result does not depend on the machine or
   its load (for CI). OL_DETERMINISTIC=1 does the same.
   --report prints the requirements: for each state relation what keeps its
   facts across ticks, what wins when an update and a delete meet, its key and
   the properties about it; for each request or route whether it is answered
   and the properties about who may run it; each proved, checked on every
   tick, or not declared.
   --show-core prints what the verified checkers were handed, exactly: the
   properties, keys, answers and eventually statements as the compiler
   translated them, and the core rules (docs/language.md, "What was proved").
   --fix applies the fixes the compiler suggests for failed proofs (each one
   checked by the verified checker) to FILE, and compiles again.
   Proofs are remembered in .ol-cache/ beside FILE (theories/Cache.v proves a
   proof's result depends only on what it is kept under); --fresh proves
   everything again.
   A project codestyles.ol is evaluated on the current source tree before
   compilation, even with cached proofs. See examples/codestyles/README.md.
   --sandbox is for untrusted programs: the network only through their to net
   contracts (no ports or widgets), and pages that only talk to this server.
   It proves everything again without reading or writing proof cache files.
   --bounds prints each rule's cost bound: what one solution of its body costs
   to evaluate, as a polynomial in the sizes of the values it matched
   (theories/Bound.v). A sandbox refuses a rule with no such bound.
   --tick-bound prints the bound on a sandboxed tick (below) for the limits
   given, where it goes, and what would lower it.
   A sandboxed server limits each tick: --input-facts N (facts a request
   makes, default 256), --state-facts N (the state's quota, default 10000),
   --value-size N (the largest value, default 65536), --int-max N (the
   largest integer in an integer column of an input or of the state, default
   the largest native integer). From these it computes the most a tick can
   cost (theories/CostCheck.v, sandbox_tick) and refuses to start if that is
   more than --tick-limit N (default 10^12); ticks then run exclusively in the
   Wasmtime sandbox with per-tick input, commit, and memory limits enforced. *)

open Olc

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

(* --fix: apply the fixes the compiler suggests (each checked by the
   verified checker) and compile again, until it compiles or has none.
   Domain-narrowing fixes (guards that drop inputs/facts) are refused unless
   --allow-narrowing is explicitly passed. *)
let fix = Array.exists (( = ) "--fix") Sys.argv
let allow_narrowing = Array.exists (( = ) "--allow-narrowing") Sys.argv

(* --stopgap: also suggest input contracts that rule a failing case out
   (Elab.stopgap); with --fix, apply those instead of the rule fixes *)
let () = if Array.exists (( = ) "--stopgap") Sys.argv then Elab.stopgap := true

(* --check-overflow: prove all integer arithmetic stays within Wasm 62-bit range [-2^62, 2^62 - 1] *)
let () = if Array.exists (( = ) "--check-overflow") Sys.argv then Elab.check_overflow := true
let () = if Array.exists (( = ) "--strict") Sys.argv then Elab.strict_mode := true
let json_output = Array.exists (( = ) "--json") Sys.argv
let profile_output = Array.exists (( = ) "--profile") Sys.argv

let json_escape s =
  let b = Buffer.create (String.length s + 8) in
  Buffer.add_char b '"';
  String.iter
    (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let emit_json_error ~file (pos : Ast.pos) (msg : string) =
  let errs =
    match !Ast.all_errors with
    | [] -> [ (pos, msg) ]
    | xs -> xs
  in
  let err_json =
    List.map
      (fun ((p : Ast.pos), m) ->
        let f = match Ast.file_of p with Some mf -> mf | None -> file in
        Printf.sprintf "{\"file\":%s,\"line\":%d,\"col\":%d,\"message\":%s}"
          (json_escape f) (Ast.line_in p) p.col (json_escape (Ast.readable m)))
      errs
  in
  let warns =
    List.rev_map
      (fun ((q : Ast.pos), m) ->
        let wf = match Ast.file_of q with Some mf -> mf | None -> file in
        Printf.sprintf "{\"file\":%s,\"line\":%d,\"col\":%d,\"message\":%s}"
          (json_escape wf) (Ast.line_in q) q.col (json_escape (Ast.readable m)))
      !Ast.warnings
  in
  Printf.printf
    "{\"ok\":false,\"file\":%s,\"errors\":[%s],\"warnings\":[%s]}\n%!"
    (json_escape file) (String.concat "," err_json) (String.concat "," warns)

let emit_json_ok ~file (p : Elab.program) =
  let warns =
    List.rev_map
      (fun ((q : Ast.pos), m) ->
        let wf = match Ast.file_of q with Some mf -> mf | None -> file in
        Printf.sprintf "{\"file\":%s,\"line\":%d,\"col\":%d,\"message\":%s}"
          (json_escape wf) (Ast.line_in q) q.col (json_escape (Ast.readable m)))
      !Ast.warnings
  in
  let strs xs = String.concat "," (List.map (fun s -> json_escape (Ast.readable s)) xs) in
  let props = List.map (fun ((d : Ast.prop_decl), _) -> d.ptext) p.Elab.prop_report in
  Printf.printf
    "{\"ok\":true,\"file\":%s,\"errors\":[],\"warnings\":[%s],\"proved\":{\"properties\":[%s],\"keys_and_answers\":[%s],\"div_warnings\":[%s],\"overflow_warnings\":[%s]}}\n%!"
    (json_escape file) (String.concat "," warns) (strs props) (strs p.Elab.keys_report)
    (strs p.Elab.div_report) (strs p.Elab.overflow_report)

(* The program's new text, beside its file and renamed (through a link, to what
   it names): a stop halfway leaves the source as it was *)
let replace_source file text =
  let real = Unix.realpath file in
  Proofcache.replace_file ~perm:((Unix.stat real).Unix.st_perm) real text

let apply_fixes file (fixes : (Ast.pos * string * Elab.fix_kind) list) =
  let src = read_file file in
  let starts = ref [ 0 ] in
  String.iteri (fun i c -> if c = '\n' then starts := (i + 1) :: !starts) src;
  let starts = Array.of_list (List.rev !starts) in
  let offset (p : Ast.pos) =
    let ln = Ast.line_in p in
    starts.(ln - 1) + p.col - 1
  in
  (* from the end, so earlier offsets stay right *)
  let sorted = List.sort (fun (a, _, _) (b, _, _) -> compare (offset b) (offset a)) fixes in
  let out =
    List.fold_left
      (fun s (p, text, _) ->
        let o = offset p in
        String.sub s 0 o ^ text ^ String.sub s o (String.length s - o))
      src sorted
  in
  replace_source file out;
  List.iter
    (fun ((p : Ast.pos), text, _) ->
      let shown =
        if String.starts_with ~prefix:", " text then String.sub text 2 (String.length text - 2)
        else if String.starts_with ~prefix:" :- " text then String.sub text 4 (String.length text - 4)
        else String.trim text
      in
      Printf.printf "%s:%d: fixed: added `%s`\n%!" file (Ast.line_in p) shown)
    (List.rev sorted)

let fresh = Array.exists (( = ) "--fresh") Sys.argv

(* what the proof cache did for the last program compiled *)
let cache_note = ref ""
let last_compile_wall = ref 0.

let rec compile ?(round = 1) ?(orig_files = Hashtbl.create 4) file =
  if not (Hashtbl.mem orig_files file) then Hashtbl.add orig_files file (read_file file);
  Proofcache.start ~sandbox:!Elab.sandbox ~fresh file;
  let wall0 = Unix.gettimeofday () in
  try
    let p = Elab.with_mem_limit (fun () -> Elab.compile ~file (read_file file)) in
    last_compile_wall := Unix.gettimeofday () -. wall0;
    if not json_output then
      List.iter
        (fun (q, msg) -> Printf.eprintf "%s: warning: %s\n%!" (Ast.where file q) (Ast.readable msg))
        (List.rev !Ast.warnings);
    Proofcache.finish ();
    let reused, checked = Proofcache.stats () in
    cache_note :=
      if reused = 0 && checked = 0 then ""
      else Printf.sprintf "; %d proofs reused from earlier compiles, %d checked now" reused checked;
    p
  with
  | Elab.Out_of_memory_limit | Out_of_memory ->
      let msg =
        Printf.sprintf "ol check stopped: it needed more than %d MB while working on: %s (the memory limit; OL_CHECK_MB or --check-mb N allows more). Make that part smaller, or split it into views."
          !Elab.check_mb !Elab.doing
      in
      if json_output then emit_json_error ~file { Ast.line = 1; col = 1 } msg
      else Printf.eprintf "%s: %s\n" file msg;
      exit 1
  | Ast.Error (p, msg) ->
    (* Apply fixes across the main file and any local `use`d module files (never stdlib outside workspace unless writable) *)
    let resolve_fix_file f =
      if not (Filename.is_relative f) && Sys.file_exists f then Some f
      else
        let rel = Filename.concat (Filename.dirname file) f in
        if Sys.file_exists rel then Some rel
        else if Sys.file_exists f then Some f
        else List.find_opt (fun u -> Sys.file_exists u && (u = f || Filename.basename u = Filename.basename f)) !Elab.modules_used
    in
    let by_file = Hashtbl.create 4 in
    List.iter
      (fun (((q : Ast.pos), _, _) as entry) ->
        let target_opt = match Ast.file_of q with Some f -> resolve_fix_file f | None -> Some file in
        match target_opt with
        | Some target when Sys.file_exists target ->
            let prev = Option.value ~default:[] (Hashtbl.find_opt by_file target) in
            Hashtbl.replace by_file target (entry :: prev)
        | _ -> ())
      !Elab.fixes;
    let all_fixes = Hashtbl.fold (fun _ v acc -> v @ acc) by_file [] in
    let has_narrowing = List.exists (fun (_, _, k) -> k = Elab.FixNarrowing) all_fixes in
    if fix && all_fixes <> [] && round <= 20 then begin
      if has_narrowing && not allow_narrowing then begin
        if json_output then emit_json_error ~file p msg
        else begin
          Printf.eprintf "%s: %s\n" (Ast.where file p) (Ast.readable msg);
          Printf.eprintf
            "%s: refused to apply --fix automatically: the suggested edit narrows a rule's domain (silently dropping inputs/facts that break the invariant). Handle the failure case explicitly, pass --fix --allow-narrowing to apply the narrowing guard anyway, or pass --fix --stopgap to add an explicit input contract.\n"
            file
        end;
        exit 1
      end
      else begin
        Hashtbl.iter
          (fun target fs ->
            if not (Hashtbl.mem orig_files target) then Hashtbl.add orig_files target (read_file target);
            apply_fixes target fs)
          by_file;
        compile ~round:(round + 1) ~orig_files file
      end
    end
    else begin
      if fix && round > 1 then begin
        let restored = ref false in
        Hashtbl.iter
          (fun target orig ->
            if Sys.file_exists target && read_file target <> orig then begin
              replace_source target orig;
              restored := true
            end)
          orig_files;
        if !restored && not json_output then
          Printf.eprintf "%s: rolled back --fix because the resulting program still failed verification:\n" file
      end;
      if json_output then emit_json_error ~file p msg
      else Printf.eprintf "%s: %s\n" (Ast.where file p) (Ast.readable msg);
      exit 1
    end

(* outcomes left to run-time monitors: [checked] ones the compiler could not prove *)
let unproved (p : Elab.program) = List.length p.Elab.keys + List.length p.Elab.answers

let strict file (p : Elab.program) =
  let n = unproved p in
  if p.Elab.div_report <> [] then begin
    Printf.eprintf "%s: --strict: %d division%s whose divisor may be 0:\n" file (List.length p.Elab.div_report)
      (if List.length p.Elab.div_report = 1 then "" else "s");
    List.iter (fun l -> Printf.eprintf "  %s\n" l) p.Elab.div_report;
    exit 1
  end;
  if !Elab.check_overflow && p.Elab.overflow_report <> [] then begin
    Printf.eprintf "%s: --check-overflow: %d arithmetic operation%s not proved within Wasm 62-bit range:\n"
      file (List.length p.Elab.overflow_report) (if List.length p.Elab.overflow_report = 1 then "" else "s");
    List.iter (fun l -> Printf.eprintf "  %s\n" l) p.Elab.overflow_report;
    exit 1
  end;
  if n > 0 then begin
    Printf.eprintf "%s: --strict: %d outcome%s not proved (marked checked); prove %s or drop --strict\n" file n
      (if n = 1 then " is" else "s are") (if n = 1 then "it" else "them");
    exit 1
  end

let enforce_strict_bounds file args (p : Elab.program) =
  if !Server.strict_bounds then begin
    let l = match !Server.sandbox_limits with Some l -> l | None -> failwith "no sandbox limits" in
    let rec find_flag name = function k :: v :: _ when k = name -> Some v | _ :: xs -> find_flag name xs | [] -> None in
    let memory_limit =
      match find_flag "--memory-mib" args with
      | Some n -> (
          match int_of_string_opt n with
          | Some m when m >= 1 && m * 1024 * 1024 <= Girwasm.sandbox_memory_cap -> Some (m * 1024 * 1024)
          | _ ->
              Printf.eprintf "%s: --memory-mib takes a whole number of MiB from 1 to %d\n%!"
                file (Girwasm.sandbox_memory_cap / (1024 * 1024));
              exit 2)
      | None -> if !Elab.sandbox then Some Girwasm.sandbox_memory_cap else None
    in
    match Server.strict_bounds_check p l ?wasm_instr_limit:!Server.wasm_instr_limit ?memory_limit () with
    | Ok plan ->
        let module B = Olart.Sandbox_budget in
        Printf.printf "strict-bounds ok: tick bound %s steps; wasm peak RAM %s (%s pages); wasm instr budget %s / tick\n%!"
          (Big_int_Z.string_of_big_int plan.B.w)
          (Server.fmt_bytes plan.B.wasm_peak_bytes)
          (Big_int_Z.string_of_big_int plan.B.wasm_pages)
          (Big_int_Z.string_of_big_int plan.B.wasm_instrs)
    | Error errs ->
        let k = List.length errs in
        Printf.eprintf "%s: --strict-bounds: %d bound-discipline violation%s:\n" file k (if k = 1 then "" else "s");
        List.iter (fun e -> Printf.eprintf "  - %s\n" e) errs;
        exit 1
  end

(* --bounds: print each rule's cost bound *)
let show_bounds = ref false

(* --tick-bound: print the sandbox's tick bound and where it goes *)
let show_tick_bound = ref false
(* --show-core: what the verified checkers were handed, exactly
   (Elab.core_spec), and the core rules, so a reader can check that the
   compiler translated the program's outcomes as they meant them. Nothing
   in it depends on timing, so it can be kept and diffed. *)
let show_core ?(indent = "") (p : Elab.program) =
  let pr fmt = Printf.printf ("%s" ^^ fmt) indent in
  let cs = p.Elab.core_spec in
  let cols r = match List.assoc_opt r p.Elab.rels with Some ri -> List.map fst ri.Elab.cols | None -> [] in
  let section title items show =
    if items <> [] then begin
      pr "core: %s\n" title;
      List.iter (fun x -> List.iter (fun l -> pr "  %s\n" l) (show x)) items
    end
  in
  let from (src, x) show = [ "# " ^ src; show x ] in
  section "properties (props_ok checks each of the program's, and assumes the others)" cs.Elab.cs_props
    (fun e -> from e Coreshow.prop);
  section "across ticks (next_ok)" cs.Elab.cs_next (fun e -> from e (Coreshow.prop ~next:true));
  section "keys of inputs and copies, assumed (platform_keys_hold, import)" cs.Elab.cs_input_keys
    (fun k -> [ Coreshow.key cols k ]);
  section "keys, proved (tick_keys)" cs.Elab.cs_keys (fun k -> [ Coreshow.key cols k ]);
  section "answers, proved (tick_answers)" cs.Elab.cs_answers (fun a -> [ Coreshow.answers cols a ]);
  section "eventually, proved (lcheck, eventually_met)" cs.Elab.cs_lives (fun e -> from e Coreshow.live);
  let line r =
    match List.find_opt (fun (r', _) -> r' == r) p.Elab.rules_at with
    | Some (_, pos) -> Printf.sprintf "# line %d" pos.Ast.line
    | None -> "# made by the compiler"
  in
  let rules = List.concat p.Elab.prog.Oc_core.strata @ p.Elab.prog.Oc_core.next_rules in
  section "rules" rules (fun r -> [ line r; Coreshow.rule r ])

(* A proof that got much costlier since the last compile, noticed before it
   runs out of steps or time: each proof's CPU time is kept in
   .ol-cache/FILE.costs, and one that now takes at least 0.5 s and four times
   as long as it did is reported. (Proofs remembered in the proof cache are
   not run, and keep their last time.) *)
let costs_path file =
  let dir = Filename.concat (Filename.dirname file) ".ol-cache" in
  (dir, Filename.concat dir (Filename.basename file ^ ".costs"))

(* each proof's CPU time the last time it ran, by label *)
let read_costs file =
  let _, path = costs_path file in
  let old = Hashtbl.create 64 in
  if not !Elab.sandbox then
  (try
     let ic = open_in path in
     (try
        while true do
          let l = input_line ic in
          match String.rindex_opt l '\t' with
          | Some i -> (
              match float_of_string_opt (String.sub l (i + 1) (String.length l - i - 1)) with
              | Some t -> Hashtbl.replace old (String.sub l 0 i) t
              | None -> ())
          | None -> ()
        done
      with End_of_file -> close_in ic)
   with Sys_error _ -> ());
  old

let cost_report file (p : Elab.program) =
  let grow_secs = match Option.bind (Sys.getenv_opt "OL_GROW_SECS") float_of_string_opt with Some s -> s | None -> 0.5 in
  let dir, path = costs_path file in
  let old = read_costs file in
  List.iter
    (fun (label, t) ->
      match Hashtbl.find_opt old label with
      | Some t0 when t >= grow_secs && t >= 4. *. Float.max t0 0.0001 ->
          Printf.printf "WARNING: proof grew: %s took %.1f s of CPU, %.0fx its %.2f s last time (a change made its case split larger)\n"
            label t (t /. Float.max t0 0.0001) t0
      | _ -> ())
    p.Elab.check_times;
  List.iter (fun (label, t) -> Hashtbl.replace old label t) p.Elab.check_times;
  (* a sandboxed compile writes nothing beside the source, which is someone else's *)
  if not (Proofcache.disabled || !Elab.sandbox) then
    try
      if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
      let b = Buffer.create 4096 in
      Hashtbl.iter (fun l t -> Printf.bprintf b "%s\t%.4f\n" l t) old;
      Proofcache.replace_file path (Buffer.contents b)
    with Sys_error _ -> ()

let summary ?(indent = "") ?(cache = "") (p : Elab.program) =
  let pr fmt = Printf.printf ("%s" ^^ fmt) indent in
  pr "ok: %d relations, %d rules in %d strata (+%d next rules); verified checker accepted\n"
    (List.length p.Elab.rels) p.Elab.nrules
    (List.length p.Elab.prog.Oc_core.strata)
    (List.length p.Elab.prog.Oc_core.next_rules);
  List.iter (fun policy -> pr "source policy passed (current source tree): %s\n" policy) p.Elab.source_policies;
  let show_msgs dir l =
    if l <> [] then
      pr "%s: %s\n" dir
        (String.concat ", "
           (List.map
              (fun (n, ts) ->
                n ^ "("
                ^ String.concat ", "
                    (List.map (function Oc_core.TInt -> "int" | Oc_core.TStr -> "str" | _ -> "bool") ts)
                ^ ")")
              l))
  in
  let peer = if p.Elab.side = "client" then "the server" else "clients" in
  show_msgs ("messages from " ^ peer ^ " (decoded by theories/Protocol.v)") p.Elab.msgs_in;
  show_msgs ("messages to " ^ peer) p.Elab.msgs_out;
  show_msgs "state shared with clients (kept exactly in sync, theories/Replica.v)" p.Elab.shares;
  List.iter
    (fun (r, (v, i)) ->
      let col = match List.assoc_opt r p.Elab.rels with Some ri -> fst (List.nth ri.Elab.cols i) | None -> "?" in
      pr "       each connection sees only the %s facts whose %s it views in %s (Replica.scoped_correct)\n" r col v)
    p.Elab.scopes;
  show_msgs "copies of the server's state" p.Elab.shared;
  if p.Elab.platform <> [] then begin
    pr "proved of the platform's inputs (theories/Platform.v):\n";
    List.iter (fun rp -> pr "       %s\n" (Elab.show_prop rp)) p.Elab.platform
  end;
  List.iter
    (fun (port, cmd) ->
      let names l = String.concat ", " (List.filter_map (fun (r, q) -> if q = port then Some r else None) l) in
      if port <> "%net" then
        pr "port %s (runs %s): sends it %s; it sends %s\n" port cmd (names p.Elab.ports_out) (names p.Elab.ports_in))
    p.Elab.externs;
  if p.Elab.egress_report <> [] then begin
    (* [flow_check_sound] is about runs in which every tick commits; only a
       sandbox makes sure that whether a tick is rolled back cannot depend on
       a secret (no run-time checked outcomes, no fuel limit) *)
    if !Elab.sandbox then
      pr "requests to the network, each carrying only what its contract allows (theories/Flow.v, flow_check_sound):\n"
    else
      pr
        "requests to the network, each carrying only what its contract allows in the ticks that commit (theories/Flow.v, flow_check_sound); without --sandbox, whether a tick is rolled back (a checked outcome that fails, running out of fuel, a failed write) can depend on anything, and a rolled-back tick sends nothing:\n";
    List.iter (fun l -> pr "       %s\n" l) p.Elab.egress_report
  end;
  if !Elab.sandbox then
    pr "sandboxed: the network only through those requests; pages may only load from and link to this server\n";
  (* cost bounds of the rules (theories/Bound.v, ebound_sound) *)
  (* a bound that would need more than the memory limit is left out, with a warning *)
  let bounds =
    List.filter_map
      (fun ((r : Oc_core.rule), (pos : Ast.pos)) ->
        match Elab.with_mem_limit (fun () -> Bounds.rule r) with
        | b -> Some (r, pos, b)
        | exception Bounds.Too_long ->
            pr "warning: line %d: this rule's cost has a bound, too long to write out; it is left out\n" pos.line;
            None
        | exception (Elab.Out_of_memory_limit | Out_of_memory) ->
            pr "warning: line %d: working out this rule's cost bound needed more than %d MB; it is left out
" pos.line
              !Elab.check_mb;
            None)
      p.Elab.rules_at
  in
  let unbounded = List.filter_map (fun (_, pos, b) -> match b with Error f -> Some (pos, f) | Ok _ -> None) bounds in
  let degree =
    List.fold_left (fun d (_, _, b) -> match b with Ok (c, _) -> max d (Bounds.degree_of c) | Error _ -> d) 0 bounds
  in
  if unbounded = [] then
    pr "cost of each rule bounded by a polynomial of degree %d in the sizes of what it matched (theories/Bound.v)%s\n"
      degree (if !show_bounds then ":" else "; --bounds shows them")
  else
    List.iter
      (fun ((pos : Ast.pos), (f : Bounds.failure)) ->
        pr "warning: line %s: no bound on this rule's cost%s; a sandbox refuses it\n" (Ast.show_line pos)
          (match (f.Bounds.op, f.Bounds.acc) with
           | Some op, _ -> Printf.sprintf " (it calls `%s(...)`, which has no static cost bound)" op
           | None, Some a ->
               Printf.sprintf " (a fold can make its accumulator %s more than a fixed amount bigger at each step)"
                 (Bounds.visible a)
           | None, None -> ""))
      unbounded;
  if !show_tick_bound then Option.iter (Server.tick_report p) !Server.sandbox_limits;
  if !show_bounds then
    List.iter
      (fun ((r : Oc_core.rule), (pos : Ast.pos), b) ->
        match b with
        | Ok (c, names) -> pr "  %-8s %s: %s\n" (Ast.show_line pos) r.Oc_core.head (Bounds.show c names)
        | Error _ -> ())
      bounds;
  if p.Elab.input_report <> [] || p.Elab.input_keys <> [] then begin
    pr "input contracts (validated before evaluation):\n";
    List.iter (fun (d : Ast.prop_decl) -> pr "  %-8s %s\n" (Ast.show_line d.ppos) d.ptext) p.Elab.input_report;
    List.iter (fun (r, _) -> pr "       checked input key %s\n" r) p.Elab.input_keys
  end;
  if p.Elab.contract_report <> [] then begin
    pr "contracts of what ports send (a message that breaks one is dropped on entry, Platform.inputs_of):\n";
    List.iter (fun (d : Ast.prop_decl) -> pr "  %-8s %s\n" (Ast.show_line d.ppos) d.ptext) p.Elab.contract_report
  end;
  if p.Elab.inferred <> [] then begin
    pr "inferred of views, and proved:\n";
    List.iter (fun l -> pr "       %s\n" (Ast.readable l)) p.Elab.inferred
  end;
  if p.Elab.prop_report <> [] then begin
    pr "proved for every run:\n";
    List.iter
      (fun ((d : Ast.prop_decl), n) ->
        pr "  %-8s %s   (%d rule%s)\n" (Ast.show_line d.ppos) d.ptext n (if n = 1 then "" else "s"))
      p.Elab.prop_report
  end;
  List.iter (fun l -> pr "%s\n" (Ast.readable l)) p.Elab.part_report;
  if p.Elab.keys_report <> [] then begin
    pr "keys and answers:\n";
    List.iter (fun l -> pr "       %s\n" (Ast.readable l)) p.Elab.keys_report
  end;
  (* the cost of proving: the total, and any proof slow enough to watch *)
  (let total = List.fold_left (fun a (_, t) -> a +. t) 0. p.Elab.check_times in
   let slow_after = match Sys.getenv_opt "OL_SLOW_SECS" with Some s -> float_of_string s | None -> 2.0 in
   let slow = List.filter (fun (_, t) -> t >= slow_after) p.Elab.check_times in
   pr "proofs took %.1f s of CPU%s%s\n" total
     (match p.Elab.check_times with (l, t) :: _ when t >= 0.05 -> Printf.sprintf " (slowest: %s, %.1f s)" (Ast.readable l) t | _ -> "")
     cache;
   List.iter
     (fun (l, t) ->
       pr "WARNING: slow proof: %s took %.1f s of CPU (more rules or || make it grow fast; timings vary with load)\n" (Ast.readable l) t)
     slow);
  (let n = unproved p in
   if n > 0 then
     pr "WARNING: %d outcome%s NOT proved; checked on every tick instead, where a failure rolls the tick back with a 500 (--strict rejects this)\n"
       n (if n = 1 then "" else "s"));
  List.iter (fun l -> pr "WARNING: %s (--strict rejects this)\n" (Ast.readable l)) p.Elab.div_report;
  List.iter (fun l -> pr "WARNING: %s (--check-overflow rejects this)\n" (Ast.readable l)) p.Elab.overflow_report;
  List.iter (fun (u, l) -> if u then pr "WARNING: not declared: %s (ol check --report lists every requirement)\n" (Ast.readable l)) p.Elab.requirements;
  if p.Elab.live_report <> [] then begin
    pr
      "proved to happen (theories/Live.v; by the first tick at or after the deadline, of the event named, that commits: on clock, the platform sends one every second; otherwise only an event makes one come):\n";
    List.iter (fun l -> pr "       %s\n" (Ast.readable l)) p.Elab.live_report
  end;
  if p.Elab.next_report <> [] then begin
    pr "proved across ticks (each new state, against the tick that made it):\n";
    List.iter
      (fun ((d : Ast.prop_decl), n) ->
        pr "  %-8s %s   (%d rule%s)\n" (Ast.show_line d.ppos) d.ptext n (if n = 1 then "" else "s"))
      p.Elab.next_report
  end;
  if profile_output then begin
    let total_cpu = List.fold_left (fun a (_, t) -> a +. t) 0. p.Elab.check_times in
    let reused, checked = Proofcache.stats () in
    pr "profile: wall=%.2fs, proof_cpu=%.2fs, non_proof_wall=%.2fs, cache=%d reused / %d checked, rules=%d\n"
      !last_compile_wall total_cpu (max 0. (!last_compile_wall -. total_cpu)) reused checked (List.length p.Elab.rules_at);
    let top = List.filteri (fun i _ -> i < 20) p.Elab.check_times in
    if top <> [] then begin
      pr "  slowest proofs:\n";
      List.iter (fun (l, t) -> pr "    %7.3fs  %s\n" t (Ast.readable l)) top
    end
  end

(* The client program a server serves, compiled and checked like the server,
   and checked to agree with it on every message. *)
let client_of ?(strict_ = false) file (p : Elab.program) =
  match p.Elab.client_file with
  | None -> None
  | Some (f, pos) ->
      let path = Filename.concat (Filename.dirname file) f in
      if not (Sys.file_exists path) then begin
        Printf.eprintf "%s:%s: no client program at %s\n" file (Ast.show_pos pos) path;
        exit 1
      end;
      let c = compile path in
      (* --strict covers the client too: checking it alone or through its
         server gives the same answer *)
      if strict_ then strict path c;
      let cache = !cache_note in
      let errs, report = Elab.check_pair p c in
      if errs <> [] then begin
        Printf.eprintf "%s:%s: the server and its client do not fit together:\n" file (Ast.show_pos pos);
        List.iter (fun e -> Printf.eprintf "  %s\n" e) errs;
        exit 1
      end;
      Printf.printf "client %s (runs in the browser on ol.js; agrees with the server on every message):\n" path;
      summary ~indent:"  " ~cache c;
      List.iter (fun l -> Printf.printf "  %s\n" l) report;
      if Array.exists (( = ) "--show-core") Sys.argv then show_core ~indent:"  " c;
      (* the browser gets it compiled and proved: ol.js only runs it *)
      Some c

let rec record_opt = function "--record" :: f :: _ -> Some f | _ :: r -> record_opt r | [] -> None

(* ---------- replay ---------- *)

let describe (ev : Oc_core.event) =
  let open Oc_core in
  match ev with
  | EvHttp (_, _, m, t, _, _, _, _) -> m ^ " " ^ t
  | EvBoot _ -> "boot"
  | EvClock _ -> "clock"
  | EvWsOpen (_, _, c) -> Printf.sprintf "ws #%d opened" (Zint.int_of_z c)
  | EvWsMsg (_, _, c, t) -> Printf.sprintf "ws #%d %s" (Zint.int_of_z c) (if String.length t > 50 then String.sub t 0 50 ^ "..." else t)
  | EvWsClose (_, _, c) -> Printf.sprintf "ws #%d closed" (Zint.int_of_z c)
  | EvExtern (_, _, t) -> "port: " ^ (if String.length t > 50 then String.sub t 0 50 ^ "..." else t)

(* Runs a recording's events through [p] from the recording's starting state:
   for each event, what the tick sent (or why it failed); and the final state. *)
let replay_run (p : Elab.program) (r : Devtools.recording) =
  let open Oc_core in
  let state = ref (add_facts r.Devtools.start []) in
  let results =
    List.map
      (fun (rid, ev) ->
        let inputs = inputs_of p.Elab.prog.decls (Server.schema p) ev in
        let res =
          match tick 100_000 p.Elab.prog !state inputs with
          | None -> Error "no fixpoint"
          | Some (st', out) -> (
              match Server.violations p ~before:!state inputs st' out with
              | [] ->
                  state := st';
                  Ok (List.sort compare (List.map Zint.show_fact (Server.mine rid out)))
              | errs -> Error (String.concat "; " errs))
        in
        (rid, ev, res))
      r.Devtools.events
  in
  (results, !state)

let help_text =
  Printf.sprintf
{|ol %s -- Outcome Lang compiler, verifier, and runtime

Usage:
  ol check FILE [OPTIONS]
  ol run FILE [OPTIONS]
  ol fmt FILE... [--check] [--write]
  ol test [PATH...]
  ol gen wasm FILE [OUT.wasm] [--strict] [--sandbox] [--memory-mib N]
  ol gen ts FILE [OUT.ts]
  ol verify ARTIFACT.wasm [--cert FILE] [--expect-contract SHA256] [--show-contract] [--timeout S] [--sandbox ...]
  ol instances MANIFEST --sandbox --strict [--port N] [--bind HOST] [--key-file FILE] [--tls-cert FILE --tls-key FILE] [--idle-seconds S] [--max-warm N] [--shared-process]
  ol worker FILE --worker-key FILE [--listen [HOST:]PORT] [--workers N]
  ol replay FILE LOG [--against OLD.ol]
  ol --version | -V | version
  ol --help | -h | help

Common options:
  --strict                Reject outcomes left to runtime monitoring
  --check-overflow        Prove all arithmetic stays within Wasm 62-bit integer range [-2^62, 2^62 - 1]
  --sandbox               Untrusted-program mode (Wasm-only execution + cost bounds)
  --deterministic         Step budgets only (no wall-clock proof timeouts)
  --fresh                 Ignore proof cache and re-verify everything
  --check-budget N        Proof case-splitter step budget (default 1000000)
  --proof-secs S          Per-proof wall-clock timeout in seconds (0 = unlimited)
  --check-secs S          Wall-clock limit for the whole check in seconds (0 = unlimited;
                          default 300 with --sandbox, else none)
  --check-mb N            Memory limit for proof checking in MiB (0 = unlimited)

Check options:
  --report                Print requirements coverage table
  --json                  Emit structured JSON diagnostics and summary
  --profile               Print wall-clock, proof-CPU, and cache profile breakdown
  --show-core             Print translated core program and properties
  --estimate              Predict proof cost without running proofs
  --bounds                Print per-rule symbolic cost bounds
  --tick-bound            Print whole-tick sandbox bound breakdown (routed + Wasm peak RAM/instrs)
  --strict-bounds         Require explicit `limit` caps, proved state string bounds, keyed joins,
                          guarded wide-string parses, and Wasm RAM/instruction bounds within limits
  --wasm-instr-limit N    Cap the proved Wasm instruction budget per tick (enforced with --sandbox / --strict-bounds)
  --fix [--allow-narrowing | --stopgap]
                          Apply compiler-suggested fixes (narrowing guards require --allow-narrowing)
  --admission             Verify HTTP sandbox admission profile
  --emit-admitted DIR     Write admitted artifact bundle to DIR
  --expect-contract HEX   Verify program/contract SHA-256 digest
  --claim-tick-cost N     Verify tick cost does not exceed N
  --memory-mib N          Wasm linear memory ceiling in MiB (1..128)

Run options:
  --dev                   Start immediately, prove in background, live-reload + /_ol/debug
  --port N                Listen port (default 8080)
  --bind HOST / --host H  Bind address: IPv4 or IPv6 (default 0.0.0.0; e.g. 127.0.0.1, ::, ::1)
  --tls-cert FILE         TLS certificate chain PEM (enables HTTPS/WSS)
  --tls-key FILE          TLS private key PEM (required with --tls-cert)
  --db FILE.sqlite        SQLite state file
  --metrics               Enable loopback GET /_ol/metrics (Prometheus format)
  --record LOG            Record events to LOG for `ol replay`
  --workers N             Parallel tick worker domains (default min(8, cores))
  --remote-workers LIST   Comma-separated HOST:PORT remote tick workers
  --worker-key FILE       Shared secret file for remote workers
  --secret NAME=HOST      Grant secret NAME exclusively to outbound host HOST
  --allow-cross-origin-post  Accept form posts from other sites' pages
  --hosts LIST            Host names the server goes by; any other gets a 421
  --accept-db-loss        Start on a damaged --db without what cannot be read
  --admitted DIR          Boot from pre-admitted bundle produced by --emit-admitted
  --cert ARTIFACT.wasm    Load and verify a certified carried-state Wasm artifact (.wasm + .olcert)

Sandbox limit flags (--sandbox):
  --input-facts N         Max input facts per tick (default 256)
  --state-facts N         Max state facts (default 10000)
  --value-size N          Max value size (default 65536)
  --int-max N             Max integer magnitude
  --tick-limit N          Max admitted reference-model tick cost (default 10^12)
|} Olart.version

let parse_int_flag name v =
  match int_of_string_opt v with
  | Some n -> n
  | None -> Printf.eprintf "%s takes an integer (got %S)\n" name v; exit 2

let parse_float_flag name v =
  match float_of_string_opt v with
  | Some x when Float.is_finite x -> x
  | _ -> Printf.eprintf "%s takes a number (got %S)\n" name v; exit 2

(* the most a sandboxed program's check may take, unless --check-secs says *)
let default_check_secs = 300.

let validate_flags ~cmd ~bool_flags ~val_flags args =
  let rec loop = function
    | [] -> ()
    | f :: rest when List.mem f bool_flags -> loop rest
    | f :: _ :: rest when List.mem f val_flags -> loop rest
    | f :: [] when List.mem f val_flags ->
        Printf.eprintf "%s: %s requires a value\n" cmd f; exit 2
    | x :: _ ->
        Printf.eprintf "%s: unknown option %s (run `ol --help` for usage)\n" cmd x; exit 2
  in
  loop args

let () =
  (match Array.to_list Sys.argv with
   | [ _; ("--version" | "-V" | "version") ] ->
       Printf.printf "ol %s (wasmtime: %s)\n" Olart.version Wasmrt.version;
       exit 0
   | [ _; ("--help" | "-h" | "help") ]
   | _ :: _ :: ("--help" | "-h") :: _
   | [ _; "help"; _ ] ->
       print_string help_text;
       exit 0
   | _ -> ());
  Proofcache.random_bytes := Ol_platform.random_bytes;
  (* proofs in parallel (Par), on worker domains; OL_PROOF_WORKERS=1: one at a time *)
  (let n =
     match Option.bind (Sys.getenv_opt "OL_PROOF_WORKERS") int_of_string_opt with
     | Some n -> n
     | None -> min 8 (Pool.recommended ())
   in
   if n > 1 && Pool.available then begin
     let pool = lazy (Pool.create n) in
     Par.run := Some (fun k f -> Pool.run (Lazy.force pool) k f)
   end);
  (* --check-budget N, wherever it is *)
  let rec budget = function
    | "--check-budget" :: n :: _ -> (
        match int_of_string_opt n with
        | Some k when k > 0 -> Ol_budget.steps := k
        | _ -> Printf.eprintf "--check-budget takes a positive number of steps\n"; exit 2)
    | _ :: r -> budget r
    | [] -> ()
  in
  (* --proof-secs S, wherever it is *)
  let rec secs = function
    | "--proof-secs" :: n :: _ -> (
        match float_of_string_opt n with
        | Some k when k >= 0. -> Elab.proof_secs := k
        | _ -> Printf.eprintf "--proof-secs takes a number of seconds (0: no limit)\n"; exit 2)
    | _ :: r -> secs r
    | [] -> ()
  in
  (* --check-mb N, wherever it is *)
  let rec mb = function
    | "--check-mb" :: n :: _ -> (
        match int_of_string_opt n with
        | Some k when k >= 0 -> Elab.check_mb := k
        | _ -> Printf.eprintf "--check-mb takes a number of megabytes (0: no limit)
"; exit 2)
    | _ :: r -> mb r
    | [] -> ()
  in
  (* the sandbox's limits, wherever they are *)
  let rec limits = function
    | ("--state-facts" | "--input-facts" | "--value-size" | "--int-max" | "--tick-limit") as flag :: n :: r -> (
        match int_of_string_opt n, !Server.sandbox_limits with
        | Some k, Some l when k > 0 ->
            (match flag with
             | "--state-facts" -> Server.sandbox_limits := Some { l with Server.st_facts = k }
             | "--input-facts" -> Server.sandbox_limits := Some { l with Server.in_facts = k }
             | "--value-size" -> Server.sandbox_limits := Some { l with Server.vsize = k }
             | "--int-max" -> Server.sandbox_limits := Some { l with Server.int_max = k }
             | _ -> Server.tick_limit := k);
            limits r
        | _ -> Printf.eprintf "%s takes a positive number
" flag; exit 2)
    | "--wasm-instr-limit" :: n :: r ->
        if n <> "" && String.length n <= 40 && String.for_all (fun c -> c >= '0' && c <= '9') n then begin
          let z = Big_int_Z.big_int_of_string n in
          if Big_int_Z.sign_big_int z > 0 then (Server.wasm_instr_limit := Some z; limits r)
          else (Printf.eprintf "--wasm-instr-limit takes a positive number\n"; exit 2)
        end else (Printf.eprintf "--wasm-instr-limit takes a positive number\n"; exit 2)
    | _ :: r -> limits r
    | [] -> ()
  in
  (* --check-secs S, wherever it is: how long the whole check may take. In a
     sandbox there is a limit without the flag: the program's author chose how
     much there is to parse, prove and compile, and no limit on one step or one
     proof bounds the sum. *)
  let rec check_secs = function
    | "--check-secs" :: n :: _ -> Some n
    | _ :: r -> check_secs r
    | [] -> Sys.getenv_opt "OL_CHECK_SECS"
  in
  let check_secs =
    match check_secs (Array.to_list Sys.argv) with
    | None -> if Array.exists (( = ) "--sandbox") Sys.argv then default_check_secs else 0.
    | Some n -> (
        match float_of_string_opt n with
        | Some k when Float.is_finite k && k >= 0. -> k
        | _ -> Printf.eprintf "--check-secs (or OL_CHECK_SECS) takes a number of seconds (0: no limit)\n"; exit 2)
  in
  limits (Array.to_list Sys.argv);
  secs (Array.to_list Sys.argv);
  mb (Array.to_list Sys.argv);
  budget (Array.to_list Sys.argv);
  (* --deterministic (or OL_DETERMINISTIC=1): only step budgets, no time
     limits, so a program is proved or not whatever the machine and its load *)
  if Array.exists (( = ) "--deterministic") Sys.argv || Sys.getenv_opt "OL_DETERMINISTIC" = Some "1" then begin
    Elab.proof_secs := 0.;
    Liveness.no_cpu_limit := true
  end;
  (* --sandbox: the program may be untrusted (Elab.sandbox) *)
  if Array.exists (( = ) "--sandbox") Sys.argv then begin
    Elab.sandbox := true;
    match Array.to_list Sys.argv with
    | _ :: "gen" :: _ :: file :: _ | _ :: ("check" | "run" | "worker" | "replay") :: file :: _ ->
        Elab.sandbox_dir := Some (Filename.dirname file)
    | _ -> ()
  end;
  (* the bounds the overflow check may take numbers to have: what the host enforces *)
  if !Elab.sandbox || Array.exists (( = ) "--int-max") Sys.argv then
    Option.iter (fun l -> Elab.int_max_bound := Some (Z.of_int l.Server.int_max)) !Server.sandbox_limits;
  if Array.exists (( = ) "--bounds") Sys.argv then show_bounds := true;
  if Array.exists (( = ) "--tick-bound") Sys.argv then show_tick_bound := true;
  if Array.exists (( = ) "--strict-bounds") Sys.argv then Server.strict_bounds := true;
  (* --metrics: GET /_ol/metrics, to clients on this machine (Server.Metrics) *)
  if Array.exists (( = ) "--metrics") Sys.argv then Server.Metrics.enabled := true;
  (* --allow-cross-origin-post: the server takes posts other sites' pages send
     (Server reads the variable, which a deployment can set instead) *)
  if Array.exists (( = ) "--allow-cross-origin-post") Sys.argv then Unix.putenv "OL_ALLOW_CROSS_ORIGIN_POST" "1";
  (* --hosts LIST and --accept-db-loss: OL_HOSTS and OL_DB_ACCEPT_LOSS, for this run *)
  let rec hosts = function
    | "--hosts" :: l :: _ when l <> "" && l.[0] <> '-' -> Unix.putenv "OL_HOSTS" l
    | "--hosts" :: _ -> prerr_endline "--hosts takes the host names the server goes by, separated by commas"; exit 2
    | _ :: r -> hosts r
    | [] -> ()
  in
  hosts (Array.to_list Sys.argv);
  if Array.exists (( = ) "--accept-db-loss") Sys.argv then Unix.putenv "OL_DB_ACCEPT_LOSS" "1";
  (* Normalize CLI arguments so flags may appear before or after FILE on
     single-file / two-file subcommands (`ol check --strict app.ol`, etc.). *)
  let val_taking_flags =
    [ "--check-budget"; "--secret"; "--allow-secret"; "--allow-egress"; "--proof-secs"; "--check-secs"; "--check-mb";
      "--state-facts"; "--input-facts"; "--value-size"; "--int-max"; "--tick-limit"; "--wasm-instr-limit";
      "--emit-admitted"; "--expect-contract"; "--claim-tick-cost"; "--memory-mib"; "--memory-limit-mib";
      "--port"; "--db"; "--record"; "--workers"; "--bind"; "--host"; "--hosts";
      "--tls-cert"; "--tls-key"; "--admitted"; "--cert"; "--remote-workers"; "--worker-key";
      "--listen"; "--key-file"; "--idle-seconds"; "--max-warm"; "--against"; "--timeout" ]
  in
  let reorder_args xs =
    let rec split pos flags = function
      | [] -> List.rev pos @ List.rev flags
      | k :: v :: r when List.mem k val_taking_flags -> split pos (v :: k :: flags) r
      | k :: r when String.length k > 0 && k.[0] = '-' -> split pos (k :: flags) r
      | a :: r -> split (a :: pos) flags r
    in
    split [] [] xs
  in
  let argv_list =
    match Array.to_list Sys.argv with
    | prog :: "gen" :: kind :: rest -> prog :: "gen" :: kind :: reorder_args rest
    | prog :: (("check" | "run" | "verify" | "worker" | "instances" | "replay") as cmd) :: rest ->
        prog :: cmd :: reorder_args rest
    | other -> other
  in
  (* --secret NAME=HOST, for ol run, and for ol check of what it will run: a
     secret the operator gives the program, for one host. A sandboxed program
     that runs gets no others. *)
  (match argv_list with
   | _ :: (("run" | "check") as cmd) :: _ :: rest ->
       let rec grants = function
         | "--secret" :: g :: r -> (
             match String.index_opt g '=' with
             | Some i when i > 0 && i < String.length g - 1 ->
                 (String.sub g 0 i, String.sub g (i + 1) (String.length g - i - 1)) :: grants r
             | _ -> Printf.eprintf "--secret takes NAME=HOST (the host the secret may be sent to)\n"; exit 2)
         | _ :: r -> grants r
         | [] -> []
       in
       let g = grants rest in
       if cmd = "run" || g <> [] then Elab.secret_grants := Some g
   | _ -> ());
  if !Elab.sandbox && Array.exists (( = ) "--dev") Sys.argv then begin
    (* dev mode serves a program before it is proved *)
    prerr_endline "--sandbox runs only proved programs, so it does not combine with --dev";
    exit 2
  end;
  (match argv_list with
   | _ :: "gen" :: _ :: file :: _ | _ :: ("check" | "run" | "worker" | "replay") :: file :: _ when check_secs > 0. ->
       (try
          Deadline.start ~seconds:check_secs
            (Printf.sprintf "%s: refused: checking it took more than %g s, so nothing is admitted or started (the time limit%s; --check-secs N or OL_CHECK_SECS gives it longer, 0 has no limit)"
               file check_secs (if !Elab.sandbox then " of a sandbox" else ""))
        with Failure e -> prerr_endline e; exit 2)
   | _ -> ());
  match argv_list with
  | _ :: "fmt" :: rest ->
      let check_only = ref false and write_in_place = ref false and paths = ref [] in
      List.iter
        (function
          | "--check" -> check_only := true
          | "--write" | "-w" -> write_in_place := true
          | f when String.length f > 0 && f.[0] = '-' ->
              Printf.eprintf "ol fmt: unknown option %s (expected --check or --write)\n" f;
              exit 2
          | p -> paths := p :: !paths)
        rest;
      let rec collect_ol acc p =
        if Sys.is_directory p then
          Array.fold_left
            (fun a name ->
              if name = ".git" || name = "node_modules" || String.starts_with ~prefix:"_build" name then a
              else collect_ol a (Filename.concat p name))
            acc (Sys.readdir p)
        else if Filename.check_suffix p ".ol" then p :: acc
        else acc
      in
      let files =
        match List.rev !paths with
        | [] ->
            Printf.eprintf "usage: ol fmt FILE... [--check] [--write]\n";
            exit 2
        | ps -> List.sort compare (List.fold_left collect_ol [] ps)
      in
      if files = [] then (Printf.eprintf "ol fmt: no .ol files found\n"; exit 2);
      let unformatted = ref 0 in
      List.iter
        (fun f ->
          let src = read_file f in
          let formatted =
            try Fmt.format_source src
            with Ast.Error (pos, msg) ->
              Printf.eprintf "%s: %s\n" (Ast.where f pos) (Ast.readable msg);
              exit 1
          in
          if !check_only then begin
            if formatted <> src then begin
              Printf.printf "%s\n" f;
              incr unformatted
            end
          end
          else if !write_in_place then begin
            if formatted <> src then begin
              replace_source f formatted;
              Printf.printf "formatted %s\n" f
            end
          end
          else print_string formatted)
        files;
      if !check_only && !unformatted > 0 then exit 1
  | _ :: "test" :: rest ->
      let paths =
        List.filter
          (fun a ->
            if String.length a > 0 && a.[0] = '-' then begin
              if not (List.mem a [ "--fresh"; "--deterministic"; "--check-overflow" ]) then
                (Printf.eprintf "ol test: unknown option %s\n" a; exit 2);
              false
            end
            else true)
          rest
      in
      let rec collect_tests acc p =
        if Sys.is_directory p then
          Array.fold_left
            (fun a name ->
              if name = ".git" || name = "node_modules" || String.starts_with ~prefix:"_build" name then a
              else collect_tests a (Filename.concat p name))
            acc (Sys.readdir p)
        else if Filename.check_suffix p ".ol" then p :: acc
        else acc
      in
      let files =
        match paths with
        | [] ->
            List.filter (fun f -> Filename.check_suffix f ".test.ol") (collect_tests [] ".")
            |> List.sort compare
        | ps -> List.sort compare (List.fold_left collect_tests [] ps)
      in
      let passed = ref 0 and failed = ref 0 in
      List.iter
        (fun f ->
          let rs =
            try Oltest.run_file f
            with Ast.Error (pos, msg) ->
              [ { Oltest.file = f; name = "<compile>"; ok = false; message = Printf.sprintf "%s: %s" (Ast.where f pos) (Ast.readable msg) } ]
          in
          List.iter
            (fun (r : Oltest.test_result) ->
              if r.ok then begin
                incr passed;
                Printf.printf "PASS %s :: %s\n%!" r.file r.name
              end
              else begin
                incr failed;
                Printf.printf "FAIL %s :: %s\n  %s\n%!" r.file r.name r.message
              end)
            rs)
        files;
      Printf.printf "\n%d passed, %d failed\n" !passed !failed;
      if !failed > 0 || (!passed = 0 && paths <> []) then exit 1
  | _ :: "verify" :: file :: rest -> Certify.verify file rest
  | _ :: "instances" :: manifest :: rest ->
      if not (List.mem "--sandbox" rest && List.mem "--strict" rest) then
        (prerr_endline "ol instances requires --sandbox --strict"; exit 2);
      let rec arg name fallback = function
        | k :: v :: _ when k=name -> v | _::xs -> arg name fallback xs | [] -> fallback in
      let rec arg_opt name = function
        | k :: v :: _ when k=name -> Some v | _::xs -> arg_opt name xs | [] -> None in
      let tls =
        match arg_opt "--tls-cert" rest, arg_opt "--tls-key" rest with
        | Some c, Some k -> Some (c, k)
        | None, None -> None
        | _ -> prerr_endline "--tls-cert and --tls-key must be given together"; exit 2
      in
      (try Instance_host.serve ?tls ~shared:(List.mem "--shared-process" rest) manifest
        ~port:(parse_int_flag "--port" (arg "--port" "8080" rest))
        ~bind:(arg "--bind" "127.0.0.1" rest) ~key_file:(arg "--key-file" "" rest)
        ~idle:(parse_float_flag "--idle-seconds" (arg "--idle-seconds" "60" rest))
        ~max_warm:(parse_int_flag "--max-warm" (arg "--max-warm" "8" rest))
      with Failure msg | Invalid_argument msg | Sys_error msg -> prerr_endline msg; exit 2)
  | _ :: "check" :: file :: rest when List.mem "--estimate" rest ->
      (* what each proof will cost, predicted from the program's shape,
         without running any (Elab.estimate_costs); with the time each took
         the last time it ran, when the cost file has it *)
      Elab.proving := false;
      ignore (compile file);
      let last = read_costs file in
      let es = !Elab.last_estimates in
      Printf.printf "%d proofs, by their predicted CPU time (warned about from %s, or rules of %d nodes):\n"
        (List.length es) (Elab.show_secs !Elab.warn_secs) !Elab.warn_nodes;
      Printf.printf "  %12s %9s %12s %7s  %s\n" "predicted" "last run" "cases" "nodes" "proof";
      List.iteri
        (fun i (e : Elab.estimate) ->
          if i < 30 || e.Elab.e_secs >= !Elab.warn_secs then
            Printf.printf "  %12s %9s %12.0f %7d  %s%s\n" (Elab.show_secs e.Elab.e_secs)
              (match Hashtbl.find_opt last e.Elab.e_label with Some t -> Printf.sprintf "%.3f s" t | None -> "-")
              e.Elab.e_cases e.Elab.e_nodes e.Elab.e_label
              (match e.Elab.e_why with [] -> "" | l -> "  [" ^ String.concat "; " l ^ "]"))
        es;
      if List.length es > 30 then Printf.printf "  ... and %d cheaper ones\n" (List.length es - 30)
  | _ :: "check" :: file :: rest ->
      validate_flags ~cmd:"ol check"
        ~bool_flags:[ "--strict"; "--strict-bounds"; "--check-overflow"; "--fix"; "--allow-narrowing"; "--stopgap"; "--fresh"; "--sandbox"; "--deterministic"; "--show-core"; "--report"; "--bounds"; "--tick-bound"; "--admission"; "--json"; "--profile" ]
        ~val_flags:[ "--check-budget"; "--secret"; "--allow-secret"; "--allow-egress"; "--proof-secs"; "--check-secs"; "--check-mb"; "--state-facts"; "--input-facts"; "--value-size"; "--int-max"; "--tick-limit"; "--wasm-instr-limit"; "--emit-admitted"; "--expect-contract"; "--claim-tick-cost"; "--memory-mib" ]
        rest;
      Genwasm.with_admission_gc (fun () ->
      let p = compile file in
      (* what the verified checker said of each obligation, for --emit-admitted *)
      let server_proofs = Proofcache.snapshot () in
      if json_output then begin
        if List.mem "--strict" rest && (unproved p > 0 || p.Elab.div_report <> [] || (!Elab.check_overflow && p.Elab.overflow_report <> [])) then begin
          emit_json_error ~file { Ast.line = 1; col = 1 }
            (Printf.sprintf "--strict rejected %d unproved outcome(s), %d div warning(s), %d overflow warning(s)"
               (unproved p) (List.length p.Elab.div_report) (List.length p.Elab.overflow_report));
          exit 1
        end;
        emit_json_ok ~file p
      end
      else begin
        summary ~cache:!cache_note p;
        cost_report file p;
        if List.mem "--show-core" rest then show_core p;
        if List.mem "--report" rest then begin
          (* what the program says of its state and requests, and what it leaves unsaid *)
          print_endline "requirements (proved, checked on every tick, or NOT DECLARED):";
          List.iter (fun (_, l) -> Printf.printf "  %s\n" (Ast.readable l)) p.Elab.requirements
        end
      end;
      if not json_output && List.mem "--strict" rest then strict file p
      else if (not json_output) && !Elab.check_overflow && p.Elab.overflow_report <> [] then begin
        Printf.eprintf "%s: --check-overflow: %d arithmetic operation%s not proved within Wasm 62-bit range:\n"
          file (List.length p.Elab.overflow_report) (if List.length p.Elab.overflow_report = 1 then "" else "s");
        List.iter (fun l -> Printf.eprintf "  %s\n" l) p.Elab.overflow_report;
        exit 1
      end;
      enforce_strict_bounds file rest p;
      let client = client_of ~strict_:(List.mem "--strict" rest) file p in
      let client_proofs = if client = None then [] else Proofcache.snapshot () in
      let rec emit = function "--emit-admitted" :: dir :: _ -> Some dir | _ :: r -> emit r | [] -> None in
      let admission = List.mem "--admission" rest in
      if admission || emit rest <> None then begin
        if not !Elab.sandbox || not (List.mem "--strict" rest) then
          (prerr_endline "--admission and --emit-admitted require --sandbox --strict"; exit 2);
        (* One definition of "valid for this sandbox": the tick bound, with
           --admission the profile the HTTP instance host enforces at wake,
           and any claim a client made after its own check (Certify.admission).
           A client runs the same command without --emit-admitted. *)
        let refuse_failure f = try f () with Failure e -> Printf.eprintf "%s: not admitted: %s\n%!" file e; exit 1 in
        if emit rest <> None then refuse_failure (fun () -> Admitted.check_effects p);
        let compile memory =
          match emit rest with
          | Some dir -> Genwasm.register ~cache_dir:dir ~max_memory:memory ~fuel:(Server.fuel ()) p
          | None ->
              if Wasmrt.available then Genwasm.register ~max_memory:memory ~fuel:(Server.fuel ()) p
              else print_endline "note: this build has no Wasmtime, so the host's Wasm module was not compiled here; the platform compiles it at admission"
        in
        let bounds, memory, contract = Certify.admission ~profile:admission ~file ~args:rest ~compile p in
        (* Nothing is published unless every check and claim above held. *)
        Option.iter (fun dir -> refuse_failure (fun () ->
          Admitted.write ~bounds ~memory ~contract dir file p client ~server_proofs ~client_proofs)) (emit rest)
      end)
  | _ :: "gen" :: "wasm" :: file :: rest ->
      let out, flag_args = match rest with o :: xs when o <> "" && o.[0] <> '-' -> (Some o, xs) | xs -> (None, xs) in
      validate_flags ~cmd:"ol gen wasm"
        ~bool_flags:[ "--strict"; "--strict-bounds"; "--check-overflow"; "--sandbox"; "--fresh"; "--deterministic"; "--fix"; "--allow-narrowing"; "--stopgap"; "--bounds"; "--tick-bound" ]
        ~val_flags:[ "--memory-mib"; "--check-budget"; "--proof-secs"; "--check-secs"; "--check-mb";
                     "--state-facts"; "--input-facts"; "--value-size"; "--int-max"; "--tick-limit"; "--wasm-instr-limit";
                     "--allow-egress"; "--allow-secret"; "--secret" ]
        flag_args;
      (* A fixed proved-library cross-tick profile and an independently checked sidecar. *)
      let p = compile file in
      if List.mem "--strict" rest then strict file p
      else if !Elab.check_overflow && p.Elab.overflow_report <> [] then begin
        Printf.eprintf "%s: --check-overflow: %d arithmetic operation%s not proved within Wasm 62-bit range:\n"
          file (List.length p.Elab.overflow_report) (if List.length p.Elab.overflow_report = 1 then "" else "s");
        List.iter (fun l -> Printf.eprintf "  %s\n" l) p.Elab.overflow_report;
        exit 1
      end;
      enforce_strict_bounds file flag_args p;
      if !Elab.sandbox && not (List.mem "--strict" rest) then
        (prerr_endline "ol gen wasm --sandbox requires --strict"; exit 2);
      Certify.build ~file ~args:flag_args ~out p
  | _ :: "gen" :: "ts" :: file :: rest ->
      (* a typed TypeScript client for the server [file] *)
      let p = compile file in
      let ts = Gents.generate ~file:(Filename.basename file) p in
      (match rest with
       | out :: _ when out.[0] <> '-' ->
           let oc = open_out_bin out in
           output_string oc ts;
           close_out oc;
           Printf.printf "wrote %s (%d messages to the server, %d from it, %d shared relations)\n" out
             (List.length (List.filter (fun (i, _, _) -> i) p.Elab.msg_decls))
             (List.length (List.filter (fun (i, _, _) -> not i) p.Elab.msg_decls))
             (List.length p.Elab.shares)
       | _ -> print_string ts)
  | _ :: "replay" :: file :: recf :: rest ->
      (* replays recorded traffic: every tick again, from the recording's
         starting state; with --against OLD.ol, both versions, compared *)
      let p = compile file in
      let r = try Devtools.load_recording recf with Sys_error m | Failure m -> prerr_endline m; exit 1 in
      let results, final = replay_run p r in
      let failed = List.filter (fun (_, _, res) -> Result.is_error res) results in
      Printf.printf "replayed %d events from %s against %s: %d ticks failed; final state %d facts\n" (List.length results) recf file
        (List.length failed) (List.length final);
      List.iteri
        (fun i (rid, ev, res) ->
          if i < 10 then match res with Error e -> Printf.printf "  rid %d (%s): %s\n" rid (describe ev) e | Ok _ -> ())
        failed;
      let diffs =
        match rest with
        | "--against" :: old :: _ ->
            let q = compile old in
            let results', _ = replay_run q r in
            let d =
              List.filter_map
                (fun ((rid, ev, a), (_, _, b)) -> if a = b then None else Some (rid, ev, a, b))
                (List.combine results results')
            in
            Printf.printf "against %s: %d of %d ticks differ\n" old (List.length d) (List.length results);
            let show = function Ok l -> String.concat " " l | Error e -> "FAILED: " ^ e in
            List.iteri
              (fun i (rid, ev, a, b) ->
                if i < 10 then
                  Printf.printf "  rid %d (%s)\n    new: %s\n    old: %s\n" rid (describe ev)
                    (let x = show a in if String.length x > 200 then String.sub x 0 200 ^ "..." else x)
                    (let x = show b in if String.length x > 200 then String.sub x 0 200 ^ "..." else x))
              d;
            List.length d
        | _ -> 0
      in
      if failed <> [] || diffs > 0 then exit 1
  | _ :: "run" :: file :: rest when List.mem "--dev" rest ->
      (* dev mode: start at once, unproved (every key and answers checked on
         each tick); prove in the background; reload when the source changes *)
      let client_path (p : Elab.program) =
        Option.map (fun (f, _) -> Filename.concat (Filename.dirname file) f) p.Elab.client_file
      in
      let build () =
        let at = ref file in
        try
          let p = Elab.compile ~file (read_file file) in
          let c =
            match client_path p with
            | Some path ->
                at := path;
                let c = Elab.compile ~file:path (read_file path) in
                (match Elab.check_agreement p c with
                 | [] -> ()
                 | e :: _ -> raise (Ast.Error ({ Ast.line = 1; col = 1 }, "the server and its client do not fit together: " ^ e)));
                Some c
            | None -> None
          in
          Ok (p, c)
        with Ast.Error (pos, msg) -> Error (Printf.sprintf "%s: %s" (Ast.where !at pos) (Ast.readable msg))
      in
      let quick () =
        Elab.proving := false;
        Fun.protect ~finally:(fun () -> Elab.proving := true) build
      in
      let reprove () =
        (* everything is in the proof cache once the prover is done *)
        Proofcache.start ~fresh:false file;
        match build () with
        | Ok (p, c) ->
            Proofcache.finish ();
            Some (p, c)
        | Error m ->
            Printf.printf "dev: %s\n%!" m;
            None
      in
      let p, client =
        match quick () with
        | Ok pc -> pc
        | Error m ->
            prerr_endline m;
            exit 1
      in
      let files () =
        file :: Option.to_list (client_path p) @ !Elab.modules_used
        @ (match (client_path p, client) with
           | Some cp, Some c -> List.map (Filename.concat (Filename.dirname cp)) c.Elab.widgets
           | _ -> [])
      in
      let rec opts port db = function
        | ("--strict" | "--fix" | "--stopgap" | "--fresh" | "--dev" | "--sandbox" | "--deterministic" | "--metrics" | "--allow-cross-origin-post" | "--accept-db-loss") :: r -> opts port db r
        | ("--check-budget" | "--secret" | "--proof-secs" | "--check-secs" | "--check-mb" | "--state-facts" | "--input-facts" | "--value-size" | "--int-max" | "--tick-limit" | "--bind" | "--host" | "--hosts" | "--tls-cert" | "--tls-key") :: _ :: r -> opts port db r
        | "--port" :: n :: r -> opts (parse_int_flag "--port" n) db r
        | "--db" :: f :: r -> opts port (Some f) r
        | "--record" :: _ :: r -> opts port db r
        | "--workers" :: _ :: r -> opts port db r
        | [] -> (port, db)
        | x :: _ -> Printf.eprintf "unknown option %s (run `ol --help` for usage)\n" x; exit 2
      in
      let port, db_path = opts 8080 None rest in
      let rec arg_opt name = function k :: v :: _ when k = name -> Some v | _ :: r -> arg_opt name r | [] -> None in
      let bind = match arg_opt "--bind" rest with Some b -> b | None -> Option.value ~default:"0.0.0.0" (arg_opt "--host" rest) in
      let tls =
        match arg_opt "--tls-cert" rest, arg_opt "--tls-key" rest with
        | Some c, Some k -> Some (c, k)
        | None, None -> None
        | _ -> prerr_endline "--tls-cert and --tls-key must be given together"; exit 2
      in
      Printf.printf "dev mode: running %s unproved (keys, answers and properties are checked on every tick until it is proved)\n%!" file;
      (try
         (Genwasm.register ~fuel:(Server.fuel ()) p; Deadline.stop (); Server.serve p ~bind ?tls ~port ~db_path ~client ?record:(record_opt rest) ~dir:(Filename.dirname file)
           ~dev:{ Server.files; main = file; recompile = quick; reprove })
       with Ast.Error (pos, msg) ->
         Printf.eprintf "%s: %s\n" (Ast.where file pos) (Ast.readable msg);
         exit 1)
  | _ :: "worker" :: file :: rest ->
      (* a remote worker for servers of this program (Remote): it listens on
         --listen [HOST:]PORT (loopback unless a host is given) and serves
         only a server that proves it holds the --worker-key *)
      let p = compile file in
      let rec arg name = function x :: v :: _ when x = name -> Some v | _ :: r -> arg name r | [] -> None in
      let num name dflt =
        match arg name rest with
        | None -> dflt
        | Some v -> (match int_of_string_opt v with Some k when k >= 1 -> k | _ -> Printf.eprintf "%s takes a positive number\n" name; exit 2)
      in
      let host, port =
        match Remote.parse_listen (Option.value (arg "--listen" rest) ~default:"9200") with
        | Ok hp -> hp
        | Error msg -> prerr_endline msg; exit 2
      in
      let key =
        match arg "--worker-key" rest with
        | Some f -> (match Remote.read_key f with Ok k -> k | Error msg -> prerr_endline msg; exit 2)
        | None -> prerr_endline "ol worker needs --worker-key FILE (a shared secret the server holds too)"; exit 2
      in
      Deadline.stop ();
      Server.serve_worker p ~host ~port ~key ~workers:(num "--workers" (min 8 (Pool.recommended ())))
  | _ :: "run" :: file :: rest ->
      let rec artifact = function "--admitted" :: dir :: _ -> Some dir | _ :: r -> artifact r | [] -> None in
      let cached = match artifact rest with None -> None | Some dir ->
        if not (List.mem "--strict" rest) then (prerr_endline "--admitted requires --strict"; exit 2);
        (try Some (Admitted.load dir file) with Failure msg | Sys_error msg -> prerr_endline msg; exit 2) in
      let p = match cached with Some (p, _, _, _) -> p | None -> compile file in
      summary ~cache:!cache_note p;
      if List.mem "--strict" rest then strict file p;
      enforce_strict_bounds file rest p;
      let client = match cached with Some (_, c, _, _) -> c | None -> client_of ~strict_:(List.mem "--strict" rest) file p in
      let admitted_bounds = Option.map (fun (_,_,b,_) -> b) cached in
      let max_memory = Option.map (fun (_,_,_,m) -> m) cached in
      let rec opts port db = function
        | ("--strict" | "--strict-bounds" | "--check-overflow" | "--fix" | "--allow-narrowing" | "--stopgap" | "--fresh" | "--sandbox" | "--deterministic" | "--metrics" | "--bounds" | "--allow-cross-origin-post" | "--accept-db-loss") :: r -> opts port db r
        | ("--admitted" | "--cert" | "--bind" | "--host" | "--hosts" | "--tls-cert" | "--tls-key" | "--check-budget" | "--secret" | "--allow-secret" | "--allow-egress" | "--proof-secs" | "--check-secs" | "--check-mb" | "--remote-workers" | "--worker-key" | "--state-facts" | "--input-facts" | "--value-size" | "--int-max" | "--tick-limit" | "--wasm-instr-limit") :: _ :: r ->
            opts port db r
        | "--port" :: n :: r -> opts (parse_int_flag "--port" n) db r
        | "--db" :: f :: r -> opts port (Some f) r
        | "--record" :: _ :: r -> opts port db r
        | "--workers" :: _ :: r -> opts port db r
        | [] -> (port, db)
        | x :: _ -> Printf.eprintf "unknown option %s (run `ol --help` for usage)\n" x; exit 2
      in
      let port, db_path = opts 8080 None rest in
      let rec workers = function
        | "--workers" :: n :: _ -> (
            match int_of_string_opt n with
            | Some k when k >= 1 -> k
            | _ -> Printf.eprintf "--workers takes a positive number\n"; exit 2)
        | _ :: r -> workers r
        | [] -> min 8 (Pool.recommended ())
      in
      let rec arg name = function x :: v :: _ when x = name -> Some v | _ :: r -> arg name r | [] -> None in
      let bind = match arg "--bind" rest with Some b -> b | None -> Option.value ~default:"0.0.0.0" (arg "--host" rest) in
      let tls =
        match arg "--tls-cert" rest, arg "--tls-key" rest with
        | Some c, Some k -> Some (c, k)
        | None, None -> None
        | _ -> prerr_endline "--tls-cert and --tls-key must be given together"; exit 2
      in
      let remote_workers = match arg "--remote-workers" rest with Some l -> String.split_on_char ',' l | None -> [] in
      let worker_key =
        match arg "--worker-key" rest, remote_workers with
        | Some f, _ -> (match Remote.read_key f with Ok k -> Some k | Error msg -> prerr_endline msg; exit 2)
        | None, [] -> None
        | None, _ -> prerr_endline "--remote-workers needs --worker-key FILE (the secret its workers were started with)"; exit 2
      in
      (* remote workers run the program as it was checked *)
      let p = if remote_workers = [] && not (List.mem "--cert" rest) then Server.on_demand p else p in
      (try
         (match arg "--cert" rest with
          | Some cert_wasm ->
              if not (List.mem "--strict" rest) then (prerr_endline "--cert requires --strict"; exit 2);
              Certify.load_certified ~file ~artifact_path:cert_wasm ~args:rest ?max_memory p
          | None ->
              Genwasm.register ?cache_dir:(artifact rest) ?max_memory ~fuel:(Server.fuel ()) p);
         Deadline.stop ();
         Server.serve p ?admitted_bounds ~bind ?tls ~workers:(workers rest)
           ~remote_workers ?worker_key
           ~port ~db_path ~client
           ?record:(record_opt rest) ~dir:(Filename.dirname file)
       with Ast.Error (pos, msg) ->
         Printf.eprintf "%s: %s\n" (Ast.where file pos) (Ast.readable msg);
         exit 1)
  | _ ->
      prerr_string help_text;
      exit 2
