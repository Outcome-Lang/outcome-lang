# Two OL programs sharing delegated authority

For the full `olcoord` quickstart, genesis schema, HTTP/RFC 8693 API reference,
and proof boundary, see
[docs/delegation-coordinator.md](../../docs/delegation-coordinator.md).

Run from the repository root with installed `olcoord` and `ol` (or point to
`runtime/_build/default/coordinator/olcoord.exe` and
`runtime/_build/default/bin/ol.exe` when running from a source build):

```sh
python3 examples/delegation/demo.py "$(which olcoord)" "$(which ol)"
```

The host runner creates temporary credentials and a root grant with a shared
two-unit budget. Its operator policy permits the root owner to delegate to
`client-a` and `client-b`. The runner exchanges two child grants, starts the
coordinator and two separate sandboxed OL servers, and drives their HTTP forms.

`client_a.ol` reserves one unit and commits automatically when its verified JSON
reply arrives. `client_b.ol` reserves one unit and waits for a separate commit
form. Both effects commit into the coordinator's durable local ledger. A third
reservation is denied because the siblings share their ancestor's budget.
The runner checks the results and closes its temporary processes and database.

Each OL program receives two host environment secrets: `COORDINATOR_AUTH` and
`COORDINATOR_GRANT`. Its net port adds them to the fixed coordinator headers.
The OL program sees ordinary reservation references and receipts. Such a
reference does not authorize another program: the coordinator also checks the
authenticated owner and rechecks the current grant ancestry at commit time.
The token exchange response is consumed only by the host runner.

The source URLs use loopback port 8799. The runner substitutes its allocated
loopback port before checking each program with `ol check --sandbox`; all source
contracts, response keys, request answers and cost bounds must pass. Each
process receives only its own credentials and exact host/port secret grants.
The demo's form endpoints are local test controls; they do not authenticate
individual human users.

The current sandbox also checks browser feedback: anything in a public status
page might be copied into a later form. Both net contracts therefore list the
public receipts, status fields, and response literals as permitted dependencies.
Credentials and grant tokens remain host-owned and are absent from those lists.
`answers tick(rid)` proves a reply for every host event, including HTTP requests;
callbacks' HTTP response facts are not delivered. Unknown paths and methods get
404. The requirements report currently warns that no request-specific answer
declaration exists, even though the per-tick answer guarantee is proved.

The RFC 8693 endpoint uses a private token profile,
`urn:outcome:token-type:delegation`, with `token_type: N_A`. These opaque references
are authorization grants bound to separately authenticated clients, not OAuth
Bearer access tokens. The JSON `/v1/exchange` endpoint is a separate host adapter.
The implementation does not accept JWTs or take authority from `act` ancestry.

Run the adversarial HTTP, restart and real-client checks together:

```sh
python3 runtime/test/delegation_http_checks.py \
  runtime/_build/default/coordinator/olcoord.exe \
  runtime/_build/default/bin/ol.exe
```

The tests supplement the extracted Rocq proofs. This example has one durable
authority and a local ledger effect. It does not establish lineage-sensitive
information flow, distributed consensus, or exactly-once external effects.
