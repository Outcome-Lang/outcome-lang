# Learning OL through examples

Start with the [first-app guide](../docs/guide.md), then choose a pattern below.
[docs/language.md](../docs/language.md) defines the syntax and proof boundaries.
Examples are pure OL except [ports](ports/words.ol), which demonstrates OL's
`extern` process-port FFI boundary.

Read each program's inputs and outputs, state contracts, derived views,
mutations, then presentation. `on` and `route` blocks group related rules;
their contents do not execute in textual order. All mutations derive next
state from the same current state.

## Choose an example

| Example | What to study | What to try |
| --- | --- | --- |
| [todo](todo/todo.ol) | Typed routes, refinements, retention, named records, typed HTML, across-tick provenance | Add, toggle, clear; reject an empty title; follow the guide's rename exercise |
| [access](access/access.ol) | Recursive group inheritance, stratified negation | GET `/access/ada/handbook` and `/access/ada/payroll`; add another parent group |
| [shipping](shipping/shipping.ol) | Nominal ids, enum payloads, results, exhaustive matches | GET `/quote/42?grams=750`, then try zero or malformed weight |
| [archive](archive/archive.ol) | A `cold` relation: documents stay in SQLite and are read when a request names them | Run with `--db archive.sqlite --cache 1M`; POST a few documents to `/docs`, restart, GET `/docs/ID` and `/shelves/SHELF` |
| [projects](projects/projects.ol) | Owned state, `#next` witnesses, `upsert` | Create a project, save its draft, close it; the draft disappears too |
| [digest](digest/digest.ol) | SHA-256, bounded UTF-8 content | POST `/digest` with `text=abc`; compare with a local SHA-256 tool |
| [algorithms/histogram](algorithms/histogram.ol) | Function-local scratch array, bounded iteration, sandbox admission | GET `/ABBCJBBB` (returns `5`); check with `--sandbox` |
| [migrations](migrations/after.ol) | Stored inputs, proved schema changes | Run [before.ol](migrations/before.ol), stop it, then run `after.ol` on the same database |
| [notes/server](notes/server.ol) | A compact route template with refined text and missing-entity replies | Create, pin, delete; compare malformed and absent ids |
| [shop](shop/shop.ol) | `std/money`, integer form decoding, sums, empty aggregates | `/quote?price=12.50&qty=3&tax=825`; add two equally priced cart lines |
| [guestbook](guestbook/guestbook.ol) | Module instances, relation remapping, combined admission, routes | Sign four times with one name; examine each rate limiter's decision |
| [notes/notes](notes/notes.ol) | Session joins, visibility/deletion proofs, `always next` | Sign in as two names; verify their notes stay separate |
| [todo_live](todo_live/todo_live.ol) + [client](todo_live/todo_live_client.ol) | Typed messages, `share`/`shared`, event blocks, counts, page parts | Open two tabs; mutate in one and watch the other |
| [grid](grid/board.ol) | Composite keys, refined coordinates, records | POST `/place/1/8`, repeat for 409, then `/place/9/8` for 404 |
| [range](range/nearby.ol) | Checked input keys/conditions, grid joins, circular filtering | Feed search/move/erase facts; reject a negative radius or conflicting moves |
| [textproc](textproc/csi.ol) | Options, byte operations, a named fold accumulator | POST `/move` with a cursor sequence or `/rows` with comma-separated lines |
| [epochs](epochs/epochs.ol) | Sorted records, chronological right folds, record updates | Post benchmark epochs; compare `/status`, `/`, and `/llm` |
| [deadlines](deadlines/jobs.ol) | Host clock, explicit retention witness, `eventually` deadline liveness | POST `/jobs`, complete with `/jobs/ID/done`, or wait 10 s for timeout |
| [ports](ports/words.ol) | `extern` process ports, validated foreign input contracts, deadline fallback | POST `/notes` with `text=hello world` or `text=break the contract` |
| [egress](egress/ask.ol) | `to net`, data-flow sources, host secrets, JSON replies | Run the local mock; inspect the contract before sending a question |
| [stream](egress/stream.ol) | `reply stream`, one tick per event, closing a stream (`tell_stop`, `stop when`) | Run the local mock; tell the topic `forever` and watch the program close it |
| [arena](arena/arena.ol) | Partition groups, typed messages, a 16-slot ring buffer | Send `name`, `open`, `say`; inspect which state each event touches |
| [casefile](casefile/casefile.ol) | Authorized blob access, egress, list enumeration, human decisions | Trace `viewer -> ask -> classify -> finding -> decide` and sensitive-file exclusion |
| [delegation](delegation/README.md) | A delegated budget, reserve/commit, host credentials (`olcoord`) | Run the local demo; compare automatic and explicit commit |
| [desktop](desktop/notes.ol) | Native desktop app (`std/desktop.ol`), parts, `{with}`, OS folder picker & notifications | `ol build examples/desktop/notes.ol notes.olapp --strict` and `ol-desktop notes.olapp` |
| [codestyles](codestyles/README.md) | OL rules over source syntax, centralized copy, required template labels | Remove a label or inline a string; `ol check` points at the violation |
| [headless echo](headless/echo.ol) | Asynchronous host effects, JSON decoding | Export and run with the [headless host](../runtime/headless/README.md) |
| [headless JSON](headless/json.ol) | Arguments, JSON encoding, byte conversion | Pass text and byte values to the headless host |

`range` consumes custom facts rather than HTTP; its scenarios run in the regression
check below. [tests/rocq](../tests/rocq) holds proof examples, built by
the repository's Rocq workflow.

## Run an HTTP example

With `ol` installed natively ([docs/install.md](../docs/install.md)), run from
the repository root:

```sh
ol check examples/notes/server.ol --strict --report
ol run examples/notes/server.ol --port 8787 --db notes.sqlite
```

Use a separate database for each program. A server declaring `serve client`
checks its client and protocol too, so start with the server file.
(If you built from source without installing onto `PATH`, invoke
`runtime/_build/default/bin/ol.exe` directly, or `bash ol.sh` with Docker.)
Desktop ([docs/desktop.md](../docs/desktop.md)) and delegation
([docs/delegation-coordinator.md](../docs/delegation-coordinator.md)) have their
own launch instructions. Casefile's model URL is a placeholder; its trusted
identity comes from the Cloudflare Access adapter, not an arbitrary HTTP header.
The notes session demo signs in **by name only**: it teaches authorization of
state operations, not authentication of a real person.

## Check the collection

With Python 3 and `ol` built or on `PATH`:

```sh
python3 examples/check.py --fresh
```

Pass `--ol PATH` to test a specific `ol` binary.

The [catalog](catalog.json) lists every entry point, companion, host and teaching
feature. `python3 examples/check.py --list` validates it without a compiler.
The checker covers every example, including paired clients and the desktop module,
and checks sandboxed examples under `--sandbox`. An unlisted new `.ol` file fails
the inventory check.

`--strict` requires declared output/state outcomes to be proved. It differs from
`--sandbox`: the ordinary strict check can still report unproved cost bounds,
including folds in `textproc` and primitives in `digest` and headless programs.
The checker prints warnings from clients as well as servers. A `checked` input
contract is entry validation; its established conditions may be premises of proofs.

The sandbox examples prove `answers tick(rid)`: one reply per host event, which
includes every HTTP request. This lets their fallback avoid depending on arbitrary
paths that a browser could echo into an outbound request. The current requirements
report does not recognize this coverage as a request-specific declaration and
prints `requests: NOT DECLARED`; the per-tick answer proof is still checked.
Unrecognized paths and unsupported methods return 404 in these examples.

Behavioral checks run the actual source through multiple ticks:

```sh
cd runtime
dune exec test/examples_checks.exe
dune exec test/requirements_checks.exe
```

The first checks routes, rejected batches, escaping, ownership, money, deadlines,
desktop interactions, record ordering, and the guide's rename exercise. The second
deliberately breaks examples and requires their proofs to reject the mistakes.
Existing generated-code and partition tests also exercise these programs; see
[runtime/test/dune](../runtime/test/dune).

## Patterns to reuse

- **Decode at the boundary.** Use route types for HTTP, typed messages between OL
  programs, and `checked` conditions/keys to reject an entire invalid input batch.
  A body guard filters individual matches.
- **Name what matters.** Records replace tuple offsets such as `.1.0`. A pattern
  such as `file(id: id, ctype: content_type, ..)` exposes the columns a rule needs.
  Positional arguments remain useful for short, clear joins.
- **State the lifetime.** Use mutations for keyed entities: their facts stay until
  a rule deletes them. Explicit
  `next` remains appropriate for an unkeyed history or a deadline proof that needs
  a visible retention witness (see [deadlines](deadlines/jobs.ol)).
- **Make ordering deliberate.** `collect` sorts by value; records sort in field
  order. Put the sort key first. Right folds visit the final element first:
  prepending preserves order, while newest-first epochs are processed oldest
  first. Account for no aggregate fact when there are no matching rows.
- **Keep authorization visible.** Views such as `viewer`, `shown`, `removed`, and
  `sendable` name decisions. Their properties explain permitted effects. Reading
  a helper view does not automatically expose every fact in its derivation to a
  proof; retain the required witness where needed.
- **Separate requests from completion.** OL emits a command; a host performs it
  and delivers a later event. Correlate that reply with a pending id. Emitting an
  output is not synchronous completion of an external action.
- **Teach failure paths.** Include malformed input, missing entities, empty
  aggregates, stale replies, and deadlines where relevant. Keep the invariants
  when refactoring; clearer syntax is no reason to weaken a proved outcome.

Copy contracts and failure paths along with successful rules. Run
`check --strict --report`, then exercise the behavior you changed. Proofs establish
the properties stated; tests check further concrete behavior such as output order.
