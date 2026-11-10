# Verified delegation coordinator

`olcoord` lets multiple OL programs share constrained delegation grants, revocation
state and budgets. Its security implementation is extracted from Rocq proofs. It
has one serial authority and a durable journal; it is not an active-active or
consensus service.

The first protected operation is an accounting entry in the coordinator's own
state. Reserving holds budget against every ancestor. Committing rechecks current
authority and changes the entry to committed. That committed entry **is** the
effect; there is no callback performing an unproved external action.

## Guarantees and proof locations

| Behavior | Executable definitions and principal proof |
|---|---|
| Children preserve subject/tenant, narrow exact permissions and expiry, and decrease depth | `Delegation.v`: `check_edge`, `chain_ancestor_restricts` |
| Every ancestor is live and unrevoked | `check_chain_spec`, `revoked_ancestor_rejected`, `expired_ancestor_rejected` |
| A grant can be used only by its authenticated actor | `eligible_spec`, `coord_success_authenticated` |
| Only operator-approved delegation hops are accepted | `coord_issue_uses_allowed_edge`, `coord_apply_edges_immutable` |
| Reachable grants originate at validated configured roots | `coord_init_provenance`, `coord_replay_provenance` |
| Siblings charge the same ancestor budget and use allowance | `coord_step_valid`, `coord_apply_preserves`, `coord_reserve_fits_every_ancestor` |
| Revoking a grant releases the pending reservations under it, never a committed effect | `coord_revoke_releases_dependents` |
| Only a root's actor can revoke it (its grantor is a subject name, not a principal) | `coord_revoke_authorized`, `coord_root_revoked_by_actor` |
| A reservation cannot commit after its authority expires or an ancestor is revoked | `coord_commit_pending_authorized` |
| Exact retries do not change authority state; changed payloads conflict | `coord_retry_exact`, `coord_retry_conflict` |
| Committed effects have unique IDs; a denial changes no state at all | `coord_effects_once`, `coord_apply_failure_no_change` |
| Wire credentials are unambiguous and forwarded exactly to the verified authenticator | `protocol_auth_exact`, `duplicate_header_denied` |
| Wire results and errors round-trip through the existing verified JSON implementation | `protocol_reply_roundtrip`, `oauth_error_roundtrip` |
| Restart replay reconstructs the same state and response sequence | `journal_prepare_replays`, `journal_accept_exact`, `journal_replay_append` |
| A backward host clock cannot lower the authority's persisted time | `journal_time_monotone`, `journal_raise_related` |
| Only fresh authenticated successes are journaled; the replay of the journal always rebuilds the live state | `journal_handle_unrecorded`, `journal_handle_replays`, `protocol_apply_unchanged` |
| Missing credentials get 401 with a challenge; request framing is linear in the body size | `protocol_missing_credential_challenge`, `byte_count_length` |
| The indexed implementation behaves exactly as the specification, request by request | `impl_step_refines`, `impl_apply_refines`, `protocol_apply_impl_refines`, `protocol_init_impl_spec` |
| Client-chosen references are at most 256 bytes | `protocol_refs_bounded` |
| A requested audience or resource outside the parent is reported as `invalid_target`, only to the parent's actor | `coord_exchange_success` |
| Validated raw genesis and a replayed wire-request history preserve state safety and configured-root provenance | `journal_service_safety` |

The files are `theories/Delegation.v`, `theories/Coordination.v`,
`theories/CoordinationImpl.v`, `theories/DelegationProtocol.v` and
`theories/DelegationJournal.v`.

`Coordination.v` is the specification, stated over lists. The deployed
coordinator is the indexed implementation in `CoordinationImpl.v`: AVL maps for
grants and revocations, the current version of each reservation, the budget and
use totals charged to each grant, the reservations charged under each grant, and
receipts by (principal, key). `impl_apply_refines` proves that every request
yields exactly the specification's successor state and response, and
`protocol_apply_impl_refines` lifts that to the raw request and reply bytes, so
every theorem above holds for the running service. A request costs logarithmic
time in the history (times the delegation depth); a revocation also visits the
reservations charged under the revoked grant. Replaying a journal of n
operations takes O(n log n).
`extraction/ExtractDelegation.v` produces `runtime/delegation/delegation_core.ml`.
Do not edit the extracted file. `extraction/DelegationAssumptions.v` prints the
assumptions of the public safety theorems; the intended result for every one is
`Closed under the global context`. `scripts/verify-delegation.sh` fails unless every
audited theorem is closed and the committed extraction is byte-identical to a
fresh one.

The coordinator validates the candidate state before accepting it. Quotas are
computed from pending and committed reservations, including their authoritative
ancestor records. There is no independent SQL counter or handwritten policy
implementation. Each transition is proved to preserve the whole-ledger invariant
(`coord_step_valid`), so a request only checks the grants on its own chain; the
ledger is not re-scanned per request. Released reservations stop charging;
committed ones cannot be released. Revoking a grant releases every pending
reservation under it, so a revoked delegate cannot keep holding its ancestors'
budget. Denials change nothing, not even the idempotency receipts.

## Operator policy and credentials

Genesis is JSON decoded and validated inside the extracted implementation:

```json
{
  "credentials": [
    {"secret": "Bearer REPLACE_WITH_RANDOM_OWNER_SECRET", "principal": "owner"},
    {"secret": "Bearer REPLACE_WITH_RANDOM_WORKER_SECRET", "principal": "worker"}
  ],
  "edges": [{"from": "owner", "to": "worker"}],
  "roots": [{
    "id": "REPLACE_WITH_RANDOM_ROOT_REFERENCE",
    "subject": "alice",
    "tenant": "tenant-a",
    "actor": "owner",
    "audience": "coordinator",
    "scope": "append",
    "resource": "urn:outcome:resource:ledger",
    "expires_at": 4102444800,
    "depth": 2,
    "budget": 100,
    "uses": 10
  }]
}
```

These placeholders are not deployment credentials. The test harness generates
fresh credentials, references and short expiry times automatically.

Times are integer Unix seconds; expiry is exclusive. Numeric security values are
arbitrary-precision integers. Permissions have exact byte equality, with no
wildcards or scope hierarchy. The initial wire profile supports one audience,
scope and resource per grant; the formal kernel supports permission lists. The
resource profile uses `urn:outcome:resource:` followed by a safe ASCII identifier.

Credentials identify provisioned execution principals. They do not authenticate
the human submitting a form to an OL program. Use separate credentials/process
contexts when different tenants or grants must be isolated. Do not give those
processes another route to the protected resource or its credentials.

The graph is mandatory operator policy. Registering a principal alone does not
permit delegation to it. The graph and credentials are immutable for the journal's
lifetime; this first implementation requires the identical genesis bytes on
restart. Online policy changes, key rotation and migration require their own
validated transitions and are not implemented.

## HTTP and token-exchange profile

Every command requires exactly one `Authorization` header with a configured
credential value. The configured secret is the whole header value, scheme
included, so a client can also be provisioned with an HTTP Basic value
(`"Basic <base64 id:secret>"`) as RFC 6749 section 2.3.1 expects at a token
endpoint.

Status codes: 200 success; 401 with `WWW-Authenticate` for a missing or unknown
credential; 400 for a malformed request (including duplicated credentials);
409 for a request key reused with a different command; 403 for every authority
decision. A reference to an unknown reservation and to another principal's
reservation both answer `invalid_reservation`, and revoking an unknown grant or
one the caller may not revoke both answer `invalid_grant`, so references cannot
be probed. The token endpoint answers RFC 6749 errors `invalid_client`,
`invalid_grant` (unusable subject token or refused delegation),
`invalid_target` (RFC 8693 section 2.2.2: a requested audience or resource
outside the parent grant) or `invalid_request`. `invalid_target` is only
reported to the parent grant's actor once every other authority check has
passed, so it reveals nothing about grants the caller cannot use. Request keys
and grant, reservation and recipient references are at most 256 bytes. JSON/form command parsing and all decisions about fields and
credentials happen inside the extracted protocol. Raw HTTP framing still uses
the existing host parser. Duplicate selected headers/parameters, extra JSON
command fields, unsupported content types and transfer encoding are rejected.
Requests require canonical decimal `Content-Length`; the host closes each
connection after one request. A request is at most 80 KiB and must arrive
within 10 s; at most 64 connections are open; reads are multiplexed, so a
stalled or slow client delays nobody else.

| Endpoint | Input |
|---|---|
| `POST /oauth/token` | RFC 8693 form-encoded exchange under the private profile below |
| `POST /v1/exchange` | JSON convenience exchange for a host broker |
| `POST /v1/reserve` | JSON `request_id`, `audience`, `scope`, `resource`, `amount`; grant reference in exactly one `X-Outcome-Grant` header |
| `POST /v1/commit` | JSON `request_id`, `reservation` |
| `POST /v1/release` | JSON `request_id`, `reservation` |
| `POST /v1/status` | JSON `request_id`, `reservation` |
| `POST /v1/revoke` | JSON `request_id`, `token` |

Every new operation needs its own `request_id`. Reusing a key with the same typed
command returns its recorded result; changing that command conflicts (409). Only
successes are recorded: retrying a denied request under the same key evaluates it
again, so a reservation refused for lack of budget can succeed once budget is
released. In
particular, a status query with an old key returns the old recorded status. Use a
new key for a fresh query. A retry can return an already committed receipt after
revocation; it cannot create another effect.

Exchange retries also return the recorded issuance result, including the original
`expires_in`; they do not renew the grant or extend its stored absolute expiry.
Treat that result as a historical receipt, not a new lifetime starting at retry.

The RFC 8693 endpoint uses `grant_type=urn:ietf:params:oauth:grant-type:token-exchange`
and the **private**, unregistered token-type identifier
`urn:outcome:token-type:delegation` for `subject_token_type` and
`requested_token_type` (the latter may be omitted). Its issued token is an opaque
grant reference requiring the recipient's separate client credential. Consequently
the response has `issued_token_type` equal to that private type and `token_type=N_A`.
It is not a bearer access token, JWT, mTLS token or DPoP implementation.

The deployment extensions are `outcome_request_id`, `outcome_target_client`,
`outcome_expires_at`, `outcome_depth`, `outcome_budget` and `outcome_uses`.
The standard `subject_token`, `audience`, `scope` and `resource` parameters are
required by this restricted profile. `actor_token` and caller-supplied `act` are
unsupported. Authentication establishes the grantor; the configured graph and
parent authority determine whether the named recipient is permitted.

The JSON exchange adapter has `request_id`, `subject_token`, `target_client`,
`audience`, `scope`, `resource`, `expires_at`, `depth`, `budget`, `uses`.
It is a separate convenience interface, not the RFC's form-encoded wire format.

These choices follow [RFC 8693](https://www.rfc-editor.org/rfc/rfc8693.html),
especially sections 2.1, 2.2 and 4.1. Nested `act` entries remain informational;
the coordinator reconstructs authority from its own grant records.

## Running and checking

The repository's `ol-dev:par` image supplies Rocq and OCaml 5.3. From this worktree:

```sh
bash scripts/verify-delegation.sh
```

This builds the proofs and extraction, audits theorem assumptions, then runs the
extracted unit tests and the real HTTP/OL integration suite. `bash build.sh` remains
the standard proof-only build.

Inside that toolchain, from `runtime/`:

```sh
opam exec --switch=5.3.0+flambda -- dune build coordinator/olcoord.exe bin/ol.exe
opam exec --switch=5.3.0+flambda -- dune runtest delegation_test coordinator_test
python3 test/delegation_http_checks.py _build/default/coordinator/olcoord.exe _build/default/bin/ol.exe
```

Run the service with:

```sh
runtime/_build/default/coordinator/olcoord.exe --config genesis.json --db authority.sqlite --port 8790
```

`--check --config genesis.json` validates genesis without opening a service.
`--max-clock-step SECONDS` (default 300, 0 disables) refuses requests with 503,
persisting nothing, when the wall clock jumps further forward than the boot
clock (`/proc/uptime`) has advanced since the last served request. Otherwise
one request served during a bogus forward jump would expire every grant
permanently. The refusal lasts until the clock returns. Each persisted write
also stores a clock anchor (boot id, wall clock, boot clock); on a restart in
the same boot the coordinator refuses to start if the wall clock moved further
ahead than the boot clock since that anchor, until the operator passes
`--accept-clock`. After a reboot the boot clock restarts, so the first reading
is trusted and the coordinator says so on stderr. Without `/proc/uptime` the
guard cannot run: the coordinator refuses to start unless `--max-clock-step 0`
explicitly disables it.
The server binds only `127.0.0.1`. The integration harness starts two actual
sandboxed OL programs, injects separate secrets into the existing net port, and
checks contention and retries through real HTTP. The example programs are in
`examples/delegation/`.

## Exact proof boundary

The logical security decisions, command/state semantics, protocol interpretation,
JSON serialization and journal checks are proved and extracted. Host glue in
`runtime/coordinator/olcoord.ml` is still trusted for faithful I/O and ordering:

- It reuses the existing OL HTTP parser/sender and random source, plus SQLite
  storage helpers. HTTP byte framing and header normalization precede the proved
  protocol; they are not newly claimed to be verified.
- SQLite stores ordered event fields and headers for each fresh authenticated
  success; the extracted `journal_handle` decides which requests need an entry.
  Other requests leave the authority state unchanged and only raise a persisted
  clock floor (at most one small write per second). A transaction commits before
  publishing the successor in memory or sending its response. A storage error
  stops the service; restart replays the committed prefix. Exclusive SQLite
  locking enforces a single process for this database.
- The OS clock supplies absolute time, OS randomness supplies candidate IDs, and
  the operator protects credentials/configuration/storage. Extraction, OCaml,
  Zarith, the OS and SQLite retain their existing trusted status.

Replay checks are not authenticated storage, tamper evidence or rollback
prevention. The database contains credentials and grant material and must remain
private. A maliciously rewritten or truncated database is outside the model.
The monotonic journal clock prevents ordinary backward-clock resurrection within
the preserved history, but does not establish absolute clock correctness.

No new network TLS or cryptographic authentication library was added. The local
profile is tested; securely exposing this service across machines requires an
authenticated encrypted transport with a separately specified trust boundary.
The proofs do not establish availability under overload/partitions, constant-time
execution, timing noninterference, consensus, or exactly-once external effects.
They also do not yet extend OL's source-column flow theorem into principal/grant
information flow. Those are explicit subsequent proof projects.

The reply theorems establish the selected result fields and their encoding, not
cryptographic secrecy or whole-program noninterference. Credentials and grant
tokens are supplied through host-owned headers in the demo, whose ordinary
responses exclude them; unpredictable provisioning and the host random source
remain part of the stated boundary.
