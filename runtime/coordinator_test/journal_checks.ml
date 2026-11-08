(* Regression tests for the extracted wire/journal/state-machine composition. *)
module Exact = Z
open Delegation_core

let z = Exact.of_int
let require condition message = if not condition then failwith message

let config = {|{"credentials":[{"secret":"Bearer host-secret","principal":"issuer"}],"edges":[],"roots":[{"id":"root","subject":"user","tenant":"tenant","actor":"issuer","audience":"coordinator","scope":"append","resource":"urn:outcome:resource:ledger","expires_at":1000,"depth":2,"budget":2,"uses":2}]}|}

let headers body =
  ["authorization", "Bearer host-secret"; "content-type", "application/json";
   "content-length", string_of_int (String.length body); "x-outcome-grant", "root"]

let reserve = {|{"request_id":"reserve-1","audience":"coordinator","scope":"append","resource":"urn:outcome:resource:ledger","amount":1}|}
let commit = {|{"request_id":"commit-1","reservation":"r1"}|}
let later_commit = {|{"request_id":"commit-2","reservation":"r1"}|}

let () =
  let initial = match protocol_init_impl (z 10) config with
    | Some s -> journal_start s (z 10)
    | None -> failwith "valid wire genesis rejected"
  in
  let first, current = journal_prepare initial (z 20) "r1" "POST"
    "/v1/reserve" (headers reserve) reserve in
  require (Exact.equal first.je_status (z 200)) "reserve failed";
  require (journal_accept initial first = Some current) "prepared event did not replay";
  require (journal_accept initial {first with je_sequence = z 2} = None)
    "sequence gap accepted";
  require (journal_accept initial {first with je_status = z 403} = None)
    "changed response status accepted";
  require (journal_accept initial {first with je_response = "forged"} = None)
    "changed response body accepted";
  require (journal_accept current {first with je_sequence = z 2; je_time = z 19} = None)
    "decreasing persisted time accepted";
  let retry, retried = journal_prepare current (z 21) "unused" "POST"
    "/v1/reserve" (headers reserve) reserve in
  require (current.js_core = retried.js_core && first.je_response = retry.je_response)
    "exact retry changed authority state or receipt";
  let expired, after_expiry = journal_prepare retried (z 1000) "unused" "POST"
    "/v1/commit" (headers commit) commit in
  require (Exact.equal expired.je_status (z 403)) "expired commit accepted";
  let rollback, after_rollback = journal_prepare after_expiry (z 10) "unused" "POST"
    "/v1/commit" (headers later_commit) later_commit in
  require (Exact.equal rollback.je_time (z 1000)) "clock high-water mark lost";
  require (Exact.equal rollback.je_status (z 403)) "clock rollback resurrected grant";
  require (coord_effects (impl_abs after_rollback.js_core) = []) "denied commit produced effect";
  require (journal_replay initial [first; retry; expired; rollback] = Some after_rollback)
    "durable prefix replay differed from live transitions";
  require (journal_config_matches config config) "same genesis rejected";
  require (not (journal_config_matches config (config ^ " ")))
    "changed genesis accepted";
  (* journal_handle: only fresh authenticated successes are persisted. *)
  let anonymous = List.filter (fun (k, _) -> k <> "authorization") (headers reserve) in
  let (unauth, same), (code, _) = journal_handle initial (z 20) "r9" "POST" "/v1/reserve" anonymous reserve in
  require (unauth = None && same.js_core = initial.js_core && same.js_sequence = initial.js_sequence)
    "an unauthenticated request was journaled or changed state";
  require (Exact.equal code (z 401)) "missing credential did not get 401";
  let wrong = ("authorization", "Bearer nope") :: anonymous in
  let (rejected, _), (code, _) = journal_handle initial (z 20) "r9" "POST" "/v1/reserve" wrong reserve in
  require (rejected = None && Exact.equal code (z 401)) "a wrong credential was journaled";
  let (recorded, live), (code, _) = journal_handle initial (z 20) "r1" "POST" "/v1/reserve" (headers reserve) reserve in
  require (Exact.equal code (z 200)) "fresh reserve failed through journal_handle";
  let event = match recorded with Some e -> e | None -> failwith "fresh success was not journaled" in
  let (retried, live'), _ = journal_handle live (z 21) "x" "POST" "/v1/reserve" (headers reserve) reserve in
  require (retried = None && live'.js_core = live.js_core) "an exact retry was journaled";
  let (denied, live''), (code, _) = journal_handle live' (z 1000) "x" "POST" "/v1/commit" (headers commit) commit in
  require (denied = None && Exact.equal code (z 403)) "an expired commit was journaled or accepted";
  require (live''.js_core = live.js_core && Exact.equal live''.js_time (z 1000))
    "a denial changed state or did not raise the clock floor";
  (match journal_replay initial [event] with
   | Some r -> require (r.js_core = live''.js_core && r.js_sequence = live''.js_sequence)
       "persisted events do not rebuild the live state"
   | None -> failwith "persisted event rejected on replay");
  let raised = journal_raise_time live (z 1000) in
  let (late, _), (code, _) = journal_handle raised (z 10) "x" "POST" "/v1/commit" (headers later_commit) later_commit in
  require (late = None && Exact.equal code (z 403)) "a persisted clock floor did not survive restart";
  (* Framing and profile checks are linear: a 2 MiB body (bigger than the host
     ever admits) is rejected at once. The old String.length extraction copied
     the remaining string per character and took hours on this input. *)
  let huge = String.make (2 * 1024 * 1024) 'x' in
  let started = Sys.time () in
  let (_, (code, _)) = protocol_apply_impl (z 20) "e" "POST" "/v1/reserve" (headers huge) huge initial.js_core in
  require (Exact.equal code (z 400)) "oversized garbage body was not rejected";
  require (Sys.time () -. started < 5.) "request framing is not linear in the body size";
  print_endline "journal checks: replay, retries, corruption checks, monotonic expiry and genesis binding passed"
