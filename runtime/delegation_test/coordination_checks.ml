(* Regression checks run the extracted coordinator, never a policy replica. *)
open Delegation_core

let z = Big_int_Z.big_int_of_int
let require condition message = if not condition then failwith message
let status expected r =
  require (r.response_status = expected)
    (Printf.sprintf "expected %s, got %s" expected r.response_status)

let credentials =
  List.map (fun name -> { credential_secret = "secret-" ^ name; credential_principal = name })
    ["issuer"; "alice"; "bob"]

let edges = ["issuer", "alice"; "issuer", "bob"]

let root = {
  grant_id = "root-token"; parent_id = None; subject = "authority";
  tenant = "tenant-a"; grantor = "authority"; actor = "issuer";
  scopes = ["write"]; resources = ["urn:outcome:resource:counter"];
  audiences = ["sink"]; issued_at = z 0; expires_at = z 1000;
  remaining_depth = z 3; budget_limit = z 10; uses_limit = z 2
}

let genesis () = match coord_init (z 10) credentials edges [root] with
  | Some s -> s | None -> failwith "valid genesis rejected"

let exchange target =
  CmdExchange ("root-token", target, ["sink"], ["write"],
    ["urn:outcome:resource:counter"], z 100, z 1, z 10, z 2)
let reserve token amount =
  CmdReserve (token, "sink", "write", "urn:outcome:resource:counter", z amount)

let () =
  require (coord_init (z 10) (List.hd credentials :: credentials) edges [root] = None)
    "duplicate credential accepted";
  require (coord_init (z 10)
    ({credential_secret = "second-secret"; credential_principal = "issuer"} :: credentials) edges [root] = None)
    "duplicate principal accepted";
  require (coord_init (z 10) credentials edges [root; root] = None) "duplicate root accepted";
  require (coord_init (z 10) credentials edges [{root with budget_limit = z (-1)}] = None)
    "negative genesis budget accepted";
  require (coord_init (z 10) credentials ["issuer", "unknown"] [root] = None)
    "edge to unknown principal accepted";
  require (coord_init (z 10) credentials edges [{root with tenant = ""}] = None)
    "empty tenant accepted";
  let initial = genesis () in
  let current = ref initial and history = ref [] in
  let run ?(now=20) who key entropy cmd =
    let event = {event_now=z now; event_entropy=entropy; event_credential="secret-" ^ who;
      event_request_id=key; event_command=cmd} in
    let next, reply = coord_event_apply !current event in
    require (coord_validb next) "extracted validity invariant failed";
    current := next; history := !history @ [event]; reply
  in
  status "issued" (run "issuer" "issue-a" "child-a" (exchange "alice"));
  status "issued" (run "issuer" "issue-b" "child-b" (exchange "bob"));
  status "invalid_grant" (run "alice" "forbidden-edge" "grandchild"
    (CmdExchange ("child-a", "bob", ["sink"], ["write"],
      ["urn:outcome:resource:counter"], z 90, z 0, z 10, z 2)));
  status "invalid_grant" (run "bob" "steal-parent" "forged" (exchange "alice"));
  status "invalid_grant" (run "issuer" "amplify" "too-wide"
    (CmdExchange ("root-token", "alice", ["sink"], ["admin"],
      ["urn:outcome:resource:counter"], z 100, z 1, z 10, z 2)));
  status "invalid_grant" (run "alice" "wrong-holder" "foreign" (reserve "child-b" 1));
  let first = run "alice" "reserve-a" "reservation-a" (reserve "child-a" 6) in
  status "pending" first;
  let before_retry = !current in
  let retry = run ~now:21 "alice" "reserve-a" "different-entropy" (reserve "child-a" 6) in
  require (retry = first && !current = before_retry) "exact retry mutated state or reply";
  status "idempotency_conflict" (run "alice" "reserve-a" "unused" (reserve "child-a" 5));
  require (!current = before_retry) "conflicting retry mutated state";
  status "quota_or_state_conflict" (run "bob" "too-large" "reservation-bad" (reserve "child-b" 6));
  status "pending" (run "bob" "reserve-b" "reservation-b" (reserve "child-b" 4));
  require (Big_int_Z.eq_big_int (coord_budget_used "root-token" (!current).coord_reservations) (z 10))
    "siblings did not charge their common root";
  require (Big_int_Z.eq_big_int (coord_uses_used "root-token" (!current).coord_reservations) (z 2))
    "sibling use count did not charge common root";
  require (coord_replay initial !history = !current) "recovery lost pending reservations or their charges";
  status "invalid_reservation" (run "bob" "steal-commit" "unused" (CmdCommit "reservation-a"));
  status "invalid_reservation" (run "bob" "steal-release" "unused" (CmdRelease "reservation-a"));
  status "invalid_reservation" (run "bob" "steal-status" "unused" (CmdStatus "reservation-a"));
  status "committed" (run "alice" "commit-a" "unused" (CmdCommit "reservation-a"));
  status "committed" (run "alice" "commit-a-again" "unused" (CmdCommit "reservation-a"));
  require (List.length (coord_effects !current) = 1) "duplicate commit produced second effect";
  status "already_committed" (run "alice" "release-a" "unused" (CmdRelease "reservation-a"));
  status "revoked" (run "issuer" "revoke-parent" "unused" (CmdRevoke "root-token"));
  (* Revocation released bob's pending reservation: it can never commit. *)
  status "already_released" (run "bob" "commit-b" "unused" (CmdCommit "reservation-b"));
  let old_reserve = run "bob" "reserve-b" "unused" (reserve "child-b" 4) in
  status "pending" old_reserve;
  require (List.length (coord_effects !current) = 1) "cached reserve executed an effect";
  status "released" (run "bob" "release-b" "unused" (CmdRelease "reservation-b"));
  status "already_released" (run "bob" "commit-released" "unused" (CmdCommit "reservation-b"));
  require (Big_int_Z.eq_big_int (coord_budget_used "root-token" (!current).coord_reservations) (z 6))
    "release did not remove pending charge";
  status "invalid_grant" (run "bob" "new-after-revoke" "new-id" (reserve "child-b" 1));
  (* The earlier quota denial under this key was not cached: it is evaluated
     afresh, and the grant is now revoked. *)
  status "invalid_grant" (run "bob" "too-large" "ignored" (reserve "child-b" 6));
  let recovered = coord_replay initial !history in
  require (recovered = !current) "journal replay did not recover exact state";
  require (List.length (coord_effects recovered) = 1) "recovery repeated or lost effect";
  let old_state = !current in
  status "invalid_client" (run "unknown" "unknown-key" "unknown-id" (reserve "child-a" 0));
  require (!current = old_state) "invalid credential mutated state";
  let fresh = genesis () in
  let fresh, _ = coord_apply (z 20) "expiry-child" "secret-issuer" "issue" (exchange "alice") fresh in
  let fresh, pending = coord_apply (z 20) "expiry-res" "secret-alice" "reserve" (reserve "expiry-child" 2) fresh in
  status "pending" pending;
  let stale, reply = coord_apply (z 101) "ignored" "secret-alice" "reserve" (reserve "expiry-child" 2) fresh in
  require (stale = fresh && reply = pending) "expired retry did not retain exact prior result";
  let stale, denied = coord_apply (z 101) "ignored" "secret-alice" "commit" (CmdCommit "expiry-res") stale in
  status "invalid_grant" denied;
  require (coord_effects stale = []) "expired cached reservation authorized a new effect";
  let huge = Big_int_Z.big_int_of_string "9999999999999999999999999999999999999999" in
  let huge_state = match coord_init (z 10) credentials edges [{root with budget_limit = huge}] with
    | Some s -> s | None -> failwith "large exact budget rejected" in
  let huge_state, huge_reply = coord_apply (z 20) "huge-reservation" "secret-issuer" "huge"
    (CmdReserve ("root-token", "sink", "write", "urn:outcome:resource:counter", huge)) huge_state in
  status "pending" huge_reply;
  let _, huge_denial = coord_apply (z 20) "extra-reservation" "secret-issuer" "extra"
    (reserve "root-token" 1) huge_state in
  status "quota_or_state_conflict" huge_denial;
  let zero_state = match coord_init (z 10) credentials edges
    [{root with budget_limit = z 0; uses_limit = z 1}] with
    | Some s -> s | None -> failwith "zero budget rejected" in
  let zero_state, zero_reply = coord_apply (z 20) "zero-reservation" "secret-issuer" "zero"
    (reserve "root-token" 0) zero_state in
  status "pending" zero_reply;
  let _, zero_denial = coord_apply (z 20) "second-zero" "secret-issuer" "another-zero"
    (reserve "root-token" 0) zero_state in
  status "quota_or_state_conflict" zero_denial;
  (* A principal whose name equals a root's subject cannot revoke that root:
     a root's grantor is its subject, not a provisioned principal. *)
  let named = credentials @ [{ credential_secret = "secret-authority"; credential_principal = "authority" }] in
  let named_state = match coord_init (z 10) named edges [root] with
    | Some s -> s | None -> failwith "genesis with subject-named principal rejected" in
  let named_state', denied = coord_apply (z 20) "unused" "secret-authority" "revoke-root"
    (CmdRevoke "root-token") named_state in
  status "invalid_grant" denied;
  require (named_state' = named_state) "denied revocation changed state";
  (* Revoking a delegate releases the budget it was holding on the shared
     ancestor, and a sibling's earlier denial is re-evaluated under the same key. *)
  let shared = genesis () in
  let step who key entropy cmd st = coord_apply (z 20) entropy ("secret-" ^ who) key cmd st in
  let shared, r = step "issuer" "issue-a" "hold-a" (exchange "alice") shared in status "issued" r;
  let shared, r = step "issuer" "issue-b" "hold-b" (exchange "bob") shared in status "issued" r;
  let shared, r = step "alice" "hold" "held" (reserve "hold-a" 10) shared in status "pending" r;
  let shared, r = step "bob" "wait" "bob-1" (reserve "hold-b" 1) shared in
  status "quota_or_state_conflict" r;
  let shared, r = step "alice" "revoke-other" "unused" (CmdRevoke "hold-b") shared in
  status "invalid_grant" r;
  let shared, r = step "issuer" "revoke-a" "unused" (CmdRevoke "hold-a") shared in
  status "revoked" r;
  require (Big_int_Z.eq_big_int (coord_budget_used "root-token" shared.coord_reservations) (z 0))
    "revocation left the revoked delegate's pending charge on the root";
  let shared, r = step "bob" "wait" "bob-1" (reserve "hold-b" 1) shared in
  status "pending" r;
  let _, r = step "alice" "commit-held" "unused" (CmdCommit "held") shared in
  status "already_released" r;
  require (coord_validb shared) "revocation release broke ledger validity";
  print_endline "coordination: extracted genesis, authority, shared quotas, retries, revocation, expiry and recovery passed"
