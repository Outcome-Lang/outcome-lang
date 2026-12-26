(* Operator-owned admission artifacts. NEVER load a tenant-uploaded artifact.
   The platform builder writes this directory and mounts it read-only in workers.
   A digest detects corruption, not malicious replacement by its owner.

   [program.admitted] is a manifest in the proved codec (Cdio; Codec.v), not
   a serialized program: the compiler and limits it was made for, the source
   and policy files with their digests, the result of every proof obligation
   the admission compile asked the verified checker (keyed by this build's
   identity, as the proof cache keys them), a digest of what that compile
   produced, and the sandbox's cost data. Loading compiles the source again
   with every obligation answered from those results (Proofcache.admitted),
   so nothing is proved twice; the compile must produce exactly what
   admission produced (the digest), or loading fails closed. No program
   value is ever decoded from the file. Each loaded tick still checks input,
   state and commit quotas. *)
open Olc

module C = Oc_core

let read f =
  let ic = open_in_bin f in
  Fun.protect ~finally:(fun () -> close_in ic)
    (fun () -> really_input_string ic (in_channel_length ic))
let hash s = Digestif.SHA256.(to_hex (digest_string s))
let file_hash f = hash (read f)
let compiler () = match Lazy.force Proofcache.build with
  | Some digest -> digest
  | None -> raise (Sys_error "cannot read this executable")
(* one hash of the executable for every use of it *)
let () = Girwasm.executable := compiler
let magic = "OL-ADMITTED-4\n"
let limit = 256 * 1024 * 1024

let rec policies dir =
  let p = Filename.concat dir "codestyles.ol" in
  let here = if Sys.file_exists p then [p, file_hash p] else [p, "absent"] in
  let parent = Filename.dirname dir in
  if parent = dir then here else here @ policies parent

(* the sandbox limits and secret grants this artifact is for *)
let profile () =
  let open Cdio in
  let lim (l : Server.limits) =
    node 0 [int l.in_facts; int l.st_facts; int l.width; int l.vsize; int l.int_max; int l.name] in
  hash (to_string (node 0 [opt lim !Server.sandbox_limits; int !Server.tick_limit;
                           list (pair str str) (Option.value ~default:[] !Elab.secret_grants)]))

(* What a compile produced that a run depends on: the core program, the
   proved properties, and the keys and answers checked at run time. *)
let produced (p : Elab.program) =
  let open Cdio in
  let keys = list (pair str (list int)) in
  hash (to_string (node 0 [
    C.prog_to_cd p.Elab.prog; C.props_to_cd p.Elab.props;
    C.db_to_cd p.Elab.init; C.props_to_cd p.Elab.input_contracts;
    keys p.Elab.input_keys; list str p.Elab.div_report;
    C.props_to_cd p.Elab.contracts;
    keys p.Elab.keys; keys p.Elab.state_keys;
    list (fun (r, k, outs) -> node 0 [str r; int k; list (pair str int) outs]) p.Elab.answers;
    list (pair str int) p.Elab.caps ]))

(* ---------- the manifest ---------- *)

let proofs_cd (l : (Proofcache.key * Proofcache.res) list) =
  Cdio.(list (fun (k, r) -> match r with
    | Proofcache.Holds -> node 0 [str k]
    | Proofcache.Fails (b, gave) -> node 1 [str k; int b; bool gave]) l)

let proofs_of_cd t : (Proofcache.key * Proofcache.res) list =
  let digest t = let k = Cdio.get_str t in
    if Proofcache.is_key k then k else Cdio.bad "a proof key" in
  Cdio.get_list (function
    | C.CdNode (tag, [k]) when Cdio.is_tag 0 tag -> (digest k, Proofcache.Holds)
    | C.CdNode (tag, [k; b; g]) when Cdio.is_tag 1 tag ->
        (digest k, Proofcache.Fails (Cdio.get_int b, Cdio.get_bool g))
    | _ -> Cdio.bad "a proof result") t

let bounds_cd (b : Server.sandbox_data) =
  let open Cdio in
  node 0 [list (pair str (list int)) b.Server.sd_keys; list (pair (pair str int) int) b.Server.sd_lims;
          list (pair str int) b.Server.sd_caps; list big (Array.to_list b.Server.sd_symbols); big b.Server.sd_w]

let bounds_of_cd t : Server.sandbox_data =
  let open Cdio in
  match get_node 0 t with
  | [keys; lims; caps; symbols; w] ->
      { Server.sd_keys = get_list (get_pair get_str (get_list get_int)) keys;
        sd_lims = get_list (get_pair (get_pair get_str get_int) get_int) lims;
        sd_caps = get_list (get_pair get_str get_int) caps;
        sd_symbols = Array.of_list (get_list get_big symbols); sd_w = get_big w }
  | _ -> bad "sandbox data has five parts"

type manifest = {
  m_compiler : string; m_entry : string; m_profile : string;
  m_dependencies : (string * string) list; m_policies : (string * string) list;
  m_proofs : (Proofcache.key * Proofcache.res) list; m_produced : string;
  m_client : ((Proofcache.key * Proofcache.res) list * string) option;
  m_bounds : Server.sandbox_data;
  (* The admitted budget: this deployment's linear-memory ceiling in bytes (the
     claim the builder checked, at most the host cap), and the program/contract
     digest a client certificate pins. Both were computed by the builder. *)
  m_memory : int; m_contract : string;
}

let manifest_cd m =
  let open Cdio in
  node 0 [str m.m_compiler; str m.m_entry; str m.m_profile;
          list (pair str str) m.m_dependencies; list (pair str str) m.m_policies;
          proofs_cd m.m_proofs; str m.m_produced; opt (pair proofs_cd str) m.m_client;
          bounds_cd m.m_bounds; int m.m_memory; str m.m_contract]

let manifest_of_cd t =
  let open Cdio in
  match get_node 0 t with
  | [compiler; entry; profile; deps; pols; proofs; produced; client; bounds; memory; contract] ->
      { m_compiler = get_str compiler; m_entry = get_str entry; m_profile = get_str profile;
        m_dependencies = get_list (get_pair get_str get_str) deps;
        m_policies = get_list (get_pair get_str get_str) pols;
        m_proofs = proofs_of_cd proofs; m_produced = get_str produced;
        m_client = get_opt (get_pair proofs_of_cd get_str) client;
        m_bounds = bounds_of_cd bounds; m_memory = get_int memory; m_contract = get_str contract }
  | _ -> bad "an admission manifest has eleven parts"

(* What is read back here stands for proofs: from a directory someone else can
   write it would stand for theirs. *)
let trusted path =
  match Wasmrt.Cache.trusted path with
  | Ok _ -> ()
  | Error why -> failwith (Printf.sprintf "admitted artifact %s is not used: %s" path why)

(* What an admitted artifact cannot start: its hosts make no outbound requests
   and run no handler of the program's. Said when the artifact is made, so that
   nothing is published that loading would refuse. *)
let check_effects (p : Elab.program) =
  if List.mem_assoc "%net" p.Elab.externs then
    failwith "an admitted program cannot make outbound requests (to net): neither can the instances of ol instances. \
              Without an artifact, ol run FILE --sandbox --strict runs it";
  if p.Elab.externs <> [] || p.Elab.widgets <> [] then
    failwith "an admitted program cannot have ports or widgets"

(* ---------- writing ---------- *)

(* [server_proofs] and [client_proofs]: Proofcache.snapshot after compiling
   each (ol check, before anything else is compiled). *)
let write ?bounds ~memory ~contract dir file p client ~server_proofs ~client_proofs =
  if not !Elab.sandbox then failwith "admitted artifacts require --sandbox --strict";
  check_effects p;
  (try Unix.mkdir dir 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  trusted dir;
  let entry = Unix.realpath file in
  let client_deps =
    match p.Elab.client_file with
    | Some (f, _) -> [ Unix.realpath (Filename.concat (Filename.dirname entry) f) ]
    | None -> []
  in
  let dependencies = List.sort_uniq String.compare
    (entry :: client_deps @ List.map Unix.realpath !Elab.modules_used) in
  let m = {m_compiler = compiler (); m_entry = entry; m_profile = profile ();
    m_dependencies = List.map (fun f -> f, file_hash f) dependencies;
    m_policies = policies (Filename.dirname entry);
    m_proofs = server_proofs; m_produced = produced p;
    m_client = Option.map (fun c -> (client_proofs, produced c)) client;
    m_bounds = Server.save_sandbox (match bounds with Some b -> b | None ->
      Server.prepare_sandbox p (Option.get !Server.sandbox_limits) !Server.tick_limit);
    m_memory = memory; m_contract = contract} in
  let payload = Cdio.to_string (manifest_cd m) in
  let path = Filename.concat dir "program.admitted" in
  Cdio.write_file ~perm:0o444 path (magic ^ compiler () ^ "\n" ^ hash payload ^ "\n" ^ payload);
  Printf.printf "admitted artifact written (operator-owned): %s\n%!" path

(* ---------- loading ---------- *)

(* Compiles [f] with every proof obligation answered from [proofs]. *)
let compile_with proofs f =
  Proofcache.admitted := Some proofs;
  Fun.protect ~finally:(fun () -> Proofcache.admitted := None) (fun () ->
      Proofcache.start ~sandbox:true ~fresh:true f;
      let p =
        try Elab.compile ~file:f (read f)
        with Ast.Error (pos, msg) -> failwith (Ast.where f pos ^ ": " ^ Ast.readable msg)
      in
      Proofcache.finish ();
      p)

let load dir file =
  if not !Elab.sandbox then failwith "--admitted requires --sandbox --strict";
  let path = Filename.concat dir "program.admitted" in
  trusted dir; trusted path;
  let bytes = Cdio.read_file ~limit path in
  let n = String.length magic in
  if String.starts_with ~prefix:"OL-ADMITTED-" bytes && not (String.starts_with ~prefix:magic bytes) then
    failwith "admitted artifact was written by another version of ol: admit the program again (ol check --emit-admitted)";
  if String.length bytes < n + 130 || String.sub bytes 0 n <> magic
     || bytes.[n + 64] <> '\n' || bytes.[n + 129] <> '\n' then
    failwith "invalid admitted artifact header: not an admitted artifact, or a damaged one; admit the program again";
  if String.sub bytes n 64 <> compiler () then failwith "admitted artifact compiler changed; rebuild";
  let payload = String.sub bytes (n + 130) (String.length bytes - n - 130) in
  if hash payload <> String.sub bytes (n + 65) 64 then failwith "corrupt admitted artifact";
  (* The directory is a trusted operator input, like the compiler executable;
     its bytes are still only read by the proved decoder. *)
  let m = match Cdio.of_string payload with
    | Some t -> (try manifest_of_cd t with Cdio.Bad msg -> failwith ("corrupt admitted artifact: " ^ msg))
    | None -> failwith "corrupt admitted artifact" in
  if m.m_compiler <> compiler () then failwith "admitted artifact compiler changed; rebuild";
  if m.m_entry <> Unix.realpath file || m.m_profile <> profile () then
    failwith "admitted artifact entry or sandbox limits changed; rebuild";
  if m.m_policies <> policies (Filename.dirname m.m_entry) ||
     List.exists (fun (f, h) -> not (Sys.file_exists f) || file_hash f <> h) m.m_dependencies then
    failwith "admitted artifact source, dependency or policy changed; rebuild";
  let program = compile_with m.m_proofs file in
  if produced program <> m.m_produced then
    failwith "admitted artifact: the program compiled differently from its admission; rebuild";
  check_effects program;
  let client =
    match program.Elab.client_file, m.m_client with
    | None, None -> None
    | Some (f, _), Some (proofs, digest) ->
        let c = compile_with proofs (Filename.concat (Filename.dirname file) f) in
        if produced c <> digest then
          failwith "admitted artifact: the client compiled differently from its admission; rebuild";
        if fst (Elab.check_pair program c) <> [] then failwith "admitted artifact: the client no longer fits its server";
        Some c
    | _ -> failwith "admitted artifact: the program's client changed; rebuild"
  in
  Printf.printf "admitted artifact loaded: admission proofs reused from operator build\n%!";
  if m.m_memory < 65536 || m.m_memory > Girwasm.sandbox_memory_cap then
    failwith "invalid admitted memory budget";
  Result.iter_error (fun why -> failwith ("invalid admitted artifact: " ^ why))
    (Olart.Sandbox_budget.sound_bound m.m_bounds.Server.sd_w);
  program, client, Server.restore_sandbox program m.m_bounds, m.m_memory
