(* Operator-owned admission artifacts. NEVER load a tenant-uploaded artifact.
   The platform builder writes this directory and mounts it read-only in workers.
   A digest detects corruption, not malicious replacement by its owner. Admission
   remains a fresh strict sandbox compile. Its computed sandbox cost plan is
   cached too; each loaded tick still checks input, state and commit quotas. *)
open Olc

let read f =
  let ic = open_in_bin f in
  Fun.protect ~finally:(fun () -> close_in ic)
    (fun () -> really_input_string ic (in_channel_length ic))
let hash s = Digestif.SHA256.(to_hex (digest_string s))
let file_hash f = hash (read f)
let compiler_digest = lazy (file_hash Sys.executable_name)
let compiler () = Lazy.force compiler_digest
let magic = "OL-ADMITTED-1\n"

let rec policies dir =
  let p = Filename.concat dir "codestyles.ol" in
  let here = if Sys.file_exists p then [p, file_hash p] else [p, "absent"] in
  let parent = Filename.dirname dir in
  if parent = dir then here else here @ policies parent

let profile () = Marshal.to_string
  (!Server.sandbox_limits, !Server.tick_limit, Option.value ~default:[] !Elab.secret_grants) []

type image = {
  compiler : string; entry : string; profile : string;
  dependencies : (string * string) list; policies : (string * string) list;
  program : Elab.program; client : Elab.program option;
  bounds : Server.sandbox_data;
}

let write dir file p client =
  if not !Elab.sandbox then failwith "admitted artifacts require --sandbox --strict";
  (try Unix.mkdir dir 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  let entry = Unix.realpath file in
  let dependencies = List.sort_uniq String.compare
    (entry :: List.map Unix.realpath !Elab.modules_used) in
  let image = {compiler = compiler (); entry; profile = profile ();
    dependencies = List.map (fun f -> f, file_hash f) dependencies;
    policies = policies (Filename.dirname entry); program = p; client;
    bounds = Server.save_sandbox (Server.prepare_sandbox p (Option.get !Server.sandbox_limits) !Server.tick_limit)} in
  let payload = Marshal.to_string image [] in
  let path = Filename.concat dir "program.admitted" in
  let tmp = path ^ ".tmp" in
  let oc = open_out_bin tmp in
  Fun.protect ~finally:(fun () -> close_out oc)
    (fun () -> output_string oc (magic ^ compiler () ^ "\n" ^ hash payload ^ "\n" ^ payload));
  Unix.chmod tmp 0o444;
  Unix.rename tmp path;
  Printf.printf "admitted artifact written (operator-owned): %s\n%!" path

let load dir file =
  if not !Elab.sandbox then failwith "--admitted requires --sandbox --strict";
  let bytes = read (Filename.concat dir "program.admitted") in
  let n = String.length magic in
  if String.length bytes < n + 130 || String.sub bytes 0 n <> magic
     || bytes.[n + 64] <> '\n' || bytes.[n + 129] <> '\n' then
    failwith "invalid admitted artifact header";
  (* Check the ABI identity before decoding a value of this compiler's types. *)
  if String.sub bytes n 64 <> compiler () then failwith "admitted artifact compiler changed; rebuild";
  let payload = String.sub bytes (n + 130) (String.length bytes - n - 130) in
  if hash payload <> String.sub bytes (n + 65) 64 then failwith "corrupt admitted artifact";
  (* The directory is a trusted operator input, like the compiler executable. *)
  let image : image = Marshal.from_string payload 0 in
  if image.compiler <> compiler () then failwith "admitted artifact compiler changed; rebuild";
  if image.entry <> Unix.realpath file || image.profile <> profile () then
    failwith "admitted artifact entry or sandbox limits changed; rebuild";
  if image.policies <> policies (Filename.dirname image.entry) ||
     List.exists (fun (f, h) -> not (Sys.file_exists f) || file_hash f <> h) image.dependencies then
    failwith "admitted artifact source, dependency or policy changed; rebuild";
  if image.program.externs <> [] || image.program.widgets <> [] then
    failwith "invalid sandbox admission capabilities";
  Printf.printf "admitted artifact loaded: fresh admission proofs reused from operator build\n%!";
  image.program, image.client, Server.restore_sandbox image.program image.bounds
