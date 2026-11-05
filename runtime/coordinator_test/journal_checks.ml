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
  let initial = match protocol_init (z 10) config with
    | Some s -> journal_start s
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
  require (coord_effects after_rollback.js_core = []) "denied commit produced effect";
  require (journal_replay initial [first; retry; expired; rollback] = Some after_rollback)
    "durable prefix replay differed from live transitions";
  require (journal_config_matches config config) "same genesis rejected";
  require (not (journal_config_matches config (config ^ " ")))
    "changed genesis accepted";
  print_endline "journal checks: replay, retries, corruption checks, monotonic expiry and genesis binding passed"
