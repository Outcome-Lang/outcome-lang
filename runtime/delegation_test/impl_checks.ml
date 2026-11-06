(* The indexed implementation against the list spec, and its cost per request.
   impl_apply_refines proves these agree; this exercises the extracted code. *)
open Delegation_core

let z = Big_int_Z.big_int_of_int
let require condition message = if not condition then failwith message

let credentials =
  List.map (fun name -> { credential_secret = "secret-" ^ name; credential_principal = name })
    ["issuer"; "alice"; "bob"]
let edges = ["issuer", "alice"; "issuer", "bob"; "alice", "bob"]
let root budget uses = {
  grant_id = "root"; parent_id = None; subject = "user"; tenant = "t"; grantor = "user";
  actor = "issuer"; scopes = ["write"]; resources = ["urn:outcome:resource:r"];
  audiences = ["sink"]; issued_at = z 0; expires_at = z 1_000_000;
  remaining_depth = z 3; budget_limit = z budget; uses_limit = z uses }
let genesis budget uses = match coord_init (z 1) credentials edges [root budget uses] with
  | Some s -> s | None -> failwith "genesis rejected"

let pick l = List.nth l (Random.int (List.length l))

(* Random commands over a small pool of keys, grants and reservations, so that
   retries, conflicts, revocations and quota refusals all occur. *)
let differential () =
  Random.init 20261106;
  let spec = ref (genesis 40 30) in
  let impl = ref (impl_init !spec) in
  let grants = ref ["root"] and reservations = ref ["missing"] in
  for n = 1 to 4000 do
    let now = z (10 + n) and entropy = Printf.sprintf "e%d" n in
    let who = pick ["issuer"; "alice"; "bob"; "nobody"] in
    let key = Printf.sprintf "k%d" (Random.int 300) in
    let amount = z (Random.int 6) in
    let cmd = match Random.int 6 with
      | 0 -> CmdExchange (pick !grants, pick ["alice"; "bob"], ["sink"], ["write"],
               [pick ["urn:outcome:resource:r"; "urn:outcome:resource:other"]],
               z (100_000 + Random.int 900_000), z (Random.int 3), z (Random.int 40), z (Random.int 30))
      | 1 | 2 -> CmdReserve (pick !grants, "sink", "write", "urn:outcome:resource:r", amount)
      | 3 -> CmdCommit (pick !reservations)
      | 4 -> if Random.int 4 = 0 then CmdRevoke (pick !grants) else CmdRelease (pick !reservations)
      | _ -> CmdStatus (pick !reservations)
    in
    let secret = "secret-" ^ who in
    let s', a = coord_apply now entropy secret key cmd !spec in
    let i', b = impl_apply now entropy secret key cmd !impl in
    require (a = b) (Printf.sprintf "step %d: the implementation answered differently" n);
    require (impl_abs i' = s') (Printf.sprintf "step %d: the implementation state diverged" n);
    if a.response_ok then begin
      if a.response_token <> "" then grants := a.response_token :: !grants;
      if a.response_status = "pending" then reservations := a.response_reservation :: !reservations
    end;
    spec := s'; impl := i'
  done;
  require (List.length !grants > 5 && List.length !reservations > 20)
    "the differential run exercised too little"

(* The spec re-scans its lists per request; the implementation should not slow
   down as history grows. Compare the first and last batch of a long run. *)
let scaling () =
  let impl = ref (impl_init (genesis 1_000_000_000 1_000_000_000)) in
  let batch = 2000 and batches = 12 in
  let times = Array.make batches 0. in
  for b = 0 to batches - 1 do
    let started = Sys.time () in
    for k = 0 to batch - 1 do
      let n = b * batch + k in
      let id = Printf.sprintf "r%06d" n in
      let i, r = impl_apply (z 10) id "secret-issuer" ("reserve-" ^ id)
        (CmdReserve ("root", "sink", "write", "urn:outcome:resource:r", z 1)) !impl in
      require (r.response_status = "pending") "a reservation was refused";
      let i, r = impl_apply (z 10) "x" "secret-issuer" ("commit-" ^ id) (CmdCommit id) i in
      require (r.response_status = "committed") "a commit was refused";
      impl := i
    done;
    times.(b) <- Sys.time () -. started
  done;
  let first = times.(0) and last = times.(batches - 1) in
  Printf.printf "impl: %d requests per batch, first batch %.3fs, last batch %.3fs\n"
    (2 * batch) first last;
  require (last < 3. *. Float.max first 0.01)
    "per-request cost grows with history"

let () =
  differential ();
  scaling ();
  print_endline "impl checks: implementation matches the spec on 4000 random requests; cost stays flat over 48000 requests"
