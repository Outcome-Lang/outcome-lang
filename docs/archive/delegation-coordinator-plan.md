# Verified delegation and shared coordination

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../language.md).

Status: formal implementation plan, 2026-11-05. Branch: `codex/delegation-coordinator`.
The resulting implementation and exact proof boundary are documented in
[delegation-coordinator.md](../delegation-coordinator.md).

## Objective and proof gate

Provide a coordination authority that several sandboxed OL programs can use to
delegate constrained authority and change shared protected state. Implement the
security decisions as executable Rocq definitions, prove their properties, and
extract those same definitions for execution. A handwritten policy engine with a
separate formal model does not meet this plan.

Every new security-relevant behavior needs a named theorem and executable tests.
Unknown, malformed, unauthorized, or inconsistent inputs fail closed. No `Admitted`,
new axioms, skipped proof obligations, or runtime fallback to unverified policy.
Tests supplement proofs; they do not establish a theorem.

The host still depends on the repository's existing extraction/runtime, HTTP,
SQLite, operating system and transport assumptions. New host glue must only move
raw bytes, supply time, serialize transactions and invoke extracted functions; it
must not resolve identities, reconstruct grants, authorize, account for quotas,
interpret retries or construct security responses. List this glue explicitly in
the final proof boundary, rather than calling the entire network stack proved.

## Formal architecture

1. `Delegation.v`: exact-match permissions and validated grant chains.
2. `Coordination.v`: authenticated commands and an authoritative serial state machine.
3. `DelegationProtocol.v`: validated wire inputs, endpoint dispatch and responses,
   reusing the existing proved JSON and form/protocol primitives.
4. One extraction entry point produces the executable security implementation.
5. A small host reuses existing HTTP/SQLite facilities. It persists ordered raw
   events and replays the extracted transition on restart, avoiding an independent
   handwritten state deserializer.
6. Two sandboxed OL programs use `to net` contracts and separate host-held
   credentials to operate on the same authority. OL receives context-scoped
   references, never the host authentication secrets.

## State and threat model

A grant contains an immutable ID, optional parent ID, subject, tenant, grantor,
actor, exact scope/resource/audience sets, issue/expiry times, remaining delegation
depth, and budget/use limits. Security numbers use mathematical integers (`Z`),
extracted through the repository's existing arbitrary-precision representation.

Only authenticated, authorized transitions insert child grants. The coordinator
resolves lineage from its own grant store. Neither nested `act` claims nor request
fields assert authoritative ancestry. Root grants and credentials enter through a
validated operator-provisioned genesis; duplicate or inconsistent genesis entries
are rejected. Credentials identify execution contexts, not arbitrary human users.

The adversary controls OL code and request contents, can guess references, replay,
reorder and race requests, and can cause interrupted connections and process
restarts. The adversary does not control the operator's genesis, host credentials,
OS, trusted transport, or committed storage. Separate execution contexts are
required when data from different grants must not mix. Principal-sensitive
information flow for arbitrary OL programs is a later proof obligation, not an
implicit consequence of the present source-column flow checker.

## Required invariants and theorems

### Grant kernel

- Checker acceptance is equivalent to the specified grant/path predicates.
- Every child preserves subject and tenant, names its actual parent and grantor,
  narrows permissions and expiry, and strictly decreases delegation depth.
- Accepted chains are nonempty, rooted, have unique IDs and have no expired or
  revoked ancestor.
- Eligibility binds the authenticated caller to the leaf actor and requires the
  requested exact resource, audience and operation to be permitted.
- Restrictions are preserved transitively along an accepted chain.

### Coordination machine

- Accepted genesis and every reachable transition preserve unique authoritative
  identities/grants and the selected well-formed-state invariants.
- Authentication, parent lookup, ownership and all guards run in extracted code.
- An immutable operator-defined graph restricts permitted delegation hops;
  merely registering a recipient does not permit delegation to it.
- Outstanding plus committed charges against every ancestor stay within its
  budget/use limits. Sibling grants share the same ancestor budget.
- Revocation/expiry prevent new authorization. Any protected effect committed
  after reservation rechecks current authorization; a reservation alone is not
  permission to execute later.
- Exact retries return the recorded result without another state change/effect;
  reuse of an operation key with a different typed payload is rejected.
- Rejected commands leave protected state unchanged.
- A protected local effect and its receipt are one atomic state transition.
- Replaying the same accepted event sequence yields the same state and receipts.
- A persisted time high-water mark prevents backward host-clock movement from
  restoring expired authority within the retained journal history.

### Wire boundary

- Missing/duplicate authentication and malformed or duplicate security parameters
  are rejected before command execution.
- Decoding cannot invent a principal, parent, permission, amount or operation.
- RFC 8693 uses its form-encoded token-exchange endpoint. Any JSON convenience
  interface is explicitly a separate OL adapter. The deployment's token type and
  actor/recipient semantics are documented; unsupported token types are rejected.
- Responses expose only the specified result fields, not credential material.

## Reliability and distribution contract

The first service has one authoritative serial commit order and durable storage.
Many OL programs may use it concurrently. Loss of access to the authority fails
closed. It does not claim consensus, availability during partitions, Byzantine
fault tolerance, or safe active-active replicas.

The first protected effect is a local state update/append in the same coordinator
transition and storage commit. Arbitrary external effects require a separate
receiver idempotency/outbox protocol and proof; they are not described as exactly
once. Time comes from the existing host clock assumption, with explicit expiry
boundaries. Previously committed retries may return a receipt after revocation
but must never execute a new effect.

## Implementation sequence and ownership

1. Formal plan and interface freeze (root, with three Astra xhigh reviews).
2. Grant definitions, checker proofs and extraction (grant-kernel agent).
3. Authoritative coordination transitions and preservation/replay proofs
   (coordinator agent, depending on step 2's interface).
4. Verified protocol adapter, sandbox clients and adversarial integration tests
   (security/integration agent, depending on step 3's interface).
5. Minimal host, build integration, documentation and combined review (root).
6. Build proofs; print assumptions of public security theorems; regenerate
   extraction; run kernel, protocol, persistence, concurrent and OL integration
   tests; inspect all changed code and report exact guarantees and remaining TCB.

Implementation may simplify the operation set to retain a proved end-to-end path.
It may not silently replace a required proof with a test or assumed invariant.

## Acceptance cases

Successful allowed delegation/use; wrong identity and tenant; forged parent or
history; widened permission/expiry/depth/quota; revoked/expired ancestor; sibling
budget exhaustion under concurrent requests; changed-payload retries; exact
replays; revoke between reserve and commit; restart before/after commit and lost
responses; invalid durable records; malformed/duplicate wire fields; no secret
in OL-visible responses. Both OL clients must pass the existing sandbox checker
and communicate through the real net port.

## Protocol references

- [RFC 8693, token exchange](https://www.rfc-editor.org/rfc/rfc8693.html):
  sections 2.1, 2.2 and 4.1. Nested actors remain informational; independent
  authoritative grant state supplies the deployment's stronger semantics.
- [RFC 9700, OAuth security](https://www.rfc-editor.org/rfc/rfc9700.html):
  credential transport and token privilege restriction remain part of the
  deployment boundary.
