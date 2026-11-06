(* Executable regressions for the same checker proved in Delegation.v. *)
module Exact = Z
open Delegation_core

let z = Exact.of_int
let checks = ref 0
let check name actual =
  incr checks;
  if not actual then failwith ("grant check failed: " ^ name)

let root : grant = {
  grant_id = "root"; parent_id = None;
  subject = "owner"; tenant = "tenant-a"; grantor = "owner"; actor = "program-a";
  scopes = ["read"; "write"]; resources = ["ledger"; "archive"];
  audiences = ["coordinator"; "audit"];
  issued_at = z 0; expires_at = z 1000; remaining_depth = z 3;
  budget_limit = z 100; uses_limit = z 10;
}

let child : grant = {
  root with grant_id = "child"; parent_id = Some "root";
  grantor = "program-a"; actor = "program-b";
  scopes = ["write"]; resources = ["ledger"]; audiences = ["coordinator"];
  issued_at = z 100; expires_at = z 900; remaining_depth = z 2;
  budget_limit = z 60; uses_limit = z 6;
}

let grandchild : grant = {
  child with grant_id = "grandchild"; parent_id = Some "child";
  grantor = "program-b"; actor = "program-c";
  issued_at = z 110; expires_at = z 800; remaining_depth = z 0;
  budget_limit = z 20; uses_limit = z 2;
}

let now = z 120
let chain = [grandchild; child; root]
let allowed principal audience scope resource grants =
  eligible now [] principal audience scope resource grants

let () =
  check "root accepted" (check_chain now [] [root]);
  check "delegated chain accepted" (check_chain now [] chain);
  check "authenticated child issuance" (child_ok now "program-a" root child);
  check "exact grant equality" (grant_eqb root root);
  check "different grant inequality" (not (grant_eqb root child));
  check "empty chain refused" (not (check_chain now [] []));
  check "wrong root grantor" (not (check_chain now [] [{root with grantor = "attacker"}]));
  check "unresolved root parent" (not (check_chain now [] [{root with parent_id = Some "missing"}]));
  List.iter (fun (name, changed) ->
    check name (not (check_chain now [] [changed; root]))) [
    "tenant changed", {child with tenant = "tenant-b"};
    "subject changed", {child with subject = "attacker"};
    "grantor forged", {child with grantor = "attacker"};
    "parent forged", {child with parent_id = Some "other-root"};
    "scope widened", {child with scopes = ["admin"]};
    "resource widened", {child with resources = ["payroll"]};
    "audience widened", {child with audiences = ["attacker"]};
    "expiry widened", {child with expires_at = z 1001};
    "depth unchanged", {child with remaining_depth = z 3};
    "depth widened", {child with remaining_depth = z 4};
    "negative depth", {child with remaining_depth = z (-1)};
    "budget widened", {child with budget_limit = z 101};
    "uses widened", {child with uses_limit = z 11};
    "negative budget", {child with budget_limit = z (-1)};
    "negative uses", {child with uses_limit = z (-1)};
    "negative issue time", {child with issued_at = z (-1)};
    "future issue time", {child with issued_at = z 121};
    "empty validity interval", {child with expires_at = z 100};
    "duplicate lineage identity", {child with grant_id = "root"};
  ];
  check "issue time cannot predate parent"
    (not (check_chain now [] [{child with issued_at = z 5}; {root with issued_at = z 10}]));
  check "wrong authenticated grantor" (not (child_ok now "attacker" root child));
  check "zero depth cannot delegate"
    (not (child_ok now "program-a" {root with remaining_depth = z 0} child));
  check "leaf actor eligible" (allowed "program-c" "coordinator" "write" "ledger" chain);
  check "root actor cannot impersonate leaf"
    (not (allowed "program-a" "coordinator" "write" "ledger" chain));
  check "wrong actor refused" (not (allowed "attacker" "coordinator" "write" "ledger" chain));
  check "permission exact match" (not (allowed "program-c" "coordinator" "write:all" "ledger" chain));
  check "resource exact match" (not (allowed "program-c" "coordinator" "write" "ledger/private" chain));
  check "audience exact match" (not (allowed "program-c" "coordinator.evil" "write" "ledger" chain));
  List.iter (fun revoked ->
    check ("revoked ancestor: " ^ revoked) (not (check_chain now [revoked] chain));
    check ("revoked eligibility: " ^ revoked)
      (not (eligible now [revoked] "program-c" "coordinator" "write" "ledger" chain)))
    ["root"; "child"; "grandchild"];
  check "unrelated revocation harmless" (check_chain now ["unrelated"] chain);
  check "expiry exclusive" (not (check_chain (z 800) [] chain));
  check "last live instant" (check_chain (z 799) [] chain);
  check "issue time inclusive" (check_chain (z 110) [] chain);
  let huge = Exact.pow (z 10) 100 in
  let big_root = {root with budget_limit = huge; uses_limit = huge; expires_at = huge} in
  let big_child = {child with budget_limit = huge; uses_limit = huge; expires_at = huge} in
  check "arbitrary precision grants" (check_chain now [] [big_child; big_root]);
  check "arbitrary precision attenuation"
    (not (check_chain now [] [{big_child with budget_limit = Exact.succ huge}; big_root]));
  Printf.printf "grant_checks: %d checks passed\n" !checks
