# A critique of ol (2026-10-24)

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

A review of ol as a professional language architect or systems engineer would give it.
It is based on LANGUAGE.md, CALCULUS.md, RESEARCH.md, `bench/README.md`, the examples,
and checks against `theories/`, `runtime/lang/elab.ml`, `runtime/src/server.ml` and
`runtime/src/storage.ml` at commit 9c02022.

## Verdict

As a research artifact, this is unusually serious work: about 18k lines of axiom-free
Rocq, an extracted verified core, and a trust table more honest than most published
systems. Two things stand out as real contributions: the error messages, which give
concrete counterexamples and suggest fixes that are themselves checked, and the egress
contract (`to net`), where any string constant the contract doesn't list is treated as
a secret.

As a language people would build products on, it has three structural problems:

1. **The spec gap.** The elaborated core program is proved against the elaborated
   properties, and both come out of an untrusted elaborator.
2. **The runtime model.** A write costs time in proportion to the whole state, and
   every write commits through its own synced SQLite transaction.
3. **The surface language is too weak in its types and data**, so programmers end up
   writing code shaped by what the prover can handle.

None of these is fatal. All three are what a reviewer at a systems or PL venue, or a
team evaluating ol for production, would raise first.

## What's genuinely strong

- **The tick model.** A tick is a total, deterministic function
  `State → Inputs → State × Outputs`, with nondeterminism pushed out to the platform.
  That buys termination, replay, time-travel debugging and serializable parallelism
  almost for free. The dev tools, which recompute "why does this fact hold" instead of
  logging it, follow directly from it.
- **Outcomes as first-class declarations.** `key`, `answers ... by`, `always`,
  `always next` and `eventually ... by ... on clock` are the right vocabulary for web
  backends. "Every request gets exactly one response," proved statically, is something
  no mainstream framework gives you.
- **Untrusted search, verified check, used consistently.** Lemma guessing, strata,
  egress labeling, certificate search and partition inference are all untrusted, and a
  verified checker decides each one.
- **The protocol codec and replica theorems.** `encode_decode` gives every message
  exactly one spelling. `replica_correct` and `scoped_props` mean a client's properties
  are proved from the server's rather than assumed. That is the strongest part of the
  tierless story.
- **Diagnostics.** A concrete counterexample, confirmed by running the rules on it, plus
  a suggested fix the verified checker accepts, is better than Dafny or Liquid Haskell
  manage. Failures are also classified as "probably real" versus "the checker can't see
  into this."
- **The flow theorem.** It quantifies over "any program differing only in unlisted
  string constants": a cheap way to get noninterference without a type-level label
  system. The residual channels (timing, resource exhaustion, failed ticks) are named,
  and `--sandbox` closes the failed-tick channel.

## 1. Verification architecture

### The elaborator sits inside the trust boundary

The trust table lists the compiler (parser, types, strata) as untrusted because "its
output must pass the verified checker." That argument holds for *safety*: the extracted
`tick` won't go wrong on whatever the elaborator emits. It does not hold for *meaning*.

`elab.ml` (3,249 lines) translates everything that carries meaning: `always` formulas,
`answers` targets, `page {}` templates (including how `{for}` scopes), `from client`
desugaring, `share ... to viewer by`, and `collect`. The verified checker proves that the
core program satisfies the core properties. If the elaborator drops a conjunct, binds `_`
wrongly in a required fact, or mis-scopes a template `{for}`, the proof still succeeds,
but about the wrong thing, and nothing notices.

Ways to close or shrink the gap:

- `ol check --show-core`: print the core properties in a form close to the source, so a
  human can audit what was proved.
- Verify the elaboration of the *specification* sublanguage, which is small, even if
  program elaboration stays untrusted.
- Differential tests: random surface programs, comparing what the elaborated property
  says with a direct evaluation of the surface property on concrete ticks (the Cedar
  recipe from RESEARCH.md).

### The decision procedure decides what programs look like

The prover handles linear integer arithmetic (Fourier-Motzkin, complete only over the
rationals), equality and congruence, and treats lists, folds and strings as opaque.
In practice:

- LANGUAGE.md's "what keeps proofs cheap" section (name what a rule reacts to, bind
  computed values, declare keys of small views, one aggregate per view) is a style guide
  imposed by the prover: the classic auto-active failure mode. Users learn to write *for*
  the prover, and a harmless refactor can push a proof from 60 steps into a timeout.
- A budget of 1M steps plus a 60 s wall-clock limit per proof makes CI results depend on
  the machine: a proof that passes on a workstation can fail on a loaded runner. The step
  budget is deterministic; the wall-clock limit is not. CI should use steps only.
- Keys and views are "proved assuming each other," so one failure cascades. The docs say
  "the first error is usually the cause," but users experience it as twenty errors.

### The property language is narrow where web apps need it

Because strings are opaque, you can't state "the HTML is well-formed," "this output
contains no unescaped user input," or "this list is sorted by date." `escape_no_lt` is
proved, but nothing proves that `escape` was *called*. The server-rendered todo app
builds HTML with `++`; forgetting `escape(title)` is an XSS hole no `always` can catch.
The client `page {}` path is safe by construction; the server HTML path is not. Ur/Web
settled this with typed HTML. Either give the server a typed template, or add a
`safe_html` type that only `escape` and template literals can produce.

### Client integers run outside the proofs

In `ol.js`, integers are JavaScript doubles, exact only up to 2^53 (the trust table says
so). Any client property involving larger integers (a product of ids, an accumulated sum,
a parsed random number) is proved under Zarith semantics and runs under float semantics.
Either use a big-integer library under js_of_ocaml (`zarith_stubs_js`), or have the
checker *prove* bounds on client integers.

## 2. Language design

### The type system is too thin

Surface types are `int`, `str`, `bool`, `unit`, `list` and right-nested tuples. The core
calculus has sums (`τ + τ`), but the surface doesn't expose them.

- **No records.** `r.1.1` and `r.1.0` in the todo app are unreadable, and reordering a
  tuple silently changes meaning whenever the types line up. This is the largest
  ergonomic tax in the language.
- **No enums or sums, so the language is stringly typed:** `target("toggle", id)`,
  `stage(l, "results", ...)`, `go(l, "cancel")`, page kinds like `"check"` and `"row"`,
  `said(rid, c, "join")`. Mistype `"toggel"` and the rule never fires; the program
  type-checks and the prover won't object unless an `answers` happens to cover it. An
  `enum` type turns these into type errors, and helps the prover: case splits over a
  closed enum are finite.
- **No option type.** `not items(rid, _)` stands in for "none," which forces a two-rule
  pattern every time something might be empty.

### Partial operations quietly return a value

From `theories/Expr.v`:

- `x / 0 = 0` and `x mod 0 = x` (the Z conventions).
- `int("12abc") = 12`, `int("abc") = 0`, `int("") = 0`, `int("-") = 0`: `parse_digits`
  stops at the first non-digit (`theories/Expr.v:217`).

Totality is the right goal, but a parse failure that returns 0 is the PHP mistake:
`segment(rid, 1, s), id = int(s)` turns `/delete/abc` into `/delete/0`. The todo app
avoids this only by comparing `s == show(id)`, which nobody will remember to do. Make
`int` return an option, or make it a relation (`parse_int(s, n)`, with no fact when `s`
isn't canonical) so the failure has to be handled.

### Text is bytes

`len` counts bytes, `chars` splits bytes, `lower`/`upper` are ASCII only. So
`len(title) <= 200` is a byte limit, `chars` splits multi-byte characters, and a 16-byte
name may be 5 characters. At least validate UTF-8 at the input boundary and expose
code-point operations.

### Computation inside rules is weak, and it shows

Functions are first-order, non-recursive and inlined; `fold` is the only loop. That's
principled for termination, but `to net` replies arrive as a `str` body, and parsing JSON
with `fold` over `chars` is impractical. Either the platform needs verified decoders for
common formats (EverParse-style: declare the reply's shape the way `from client` declares
a message), or real API integration goes through ports, which `--sandbox` forbids.

### Aggregation has a set-semantics trap

`collect(e)` returns the *sorted, duplicate-free* list, so summing `collect(price)` over
orders with equal prices undercounts. `std/lists.ol`'s `seconds` exists to work around
it, but it is the classic Datalog trap and a silent wrong answer. Provide `count`, `sum`,
`min` and `max` aggregates with multiset semantics; they're also cheaper than
materializing a sorted list to fold over.

### The frame-problem tax

"Nothing persists by accident" is elegant in Dedalus and tedious in practice. Every state
relation needs a carry-over rule plus a `not touched/edited/gone` view, and that pairing
is exactly what makes key proofs expensive: the old fact and the new one must be proved
disjoint. A `replace R(key) with ...` / `update` sugar that elaborates to the
keep/flip/delete triple would remove most of the key-proof failures the counterexample
machinery currently spends its effort explaining.

### Time and identity are the same thing

`rid = max(now_ms, last_rid + 1)` (`runtime/src/server.ml:205`) is both the unique id
and the clock:

- Above 1,000 ticks per second, `rid` runs ahead of wall time, and the gap grows under
  sustained load. `eventually ... by since + 10000 on clock` then fires early in real
  time, because the clock tick's `rid` is inflated too.
- Entity ids reveal when the entity was created: a minor information leak in the system
  that cares most about egress.
- One fresh id per tick makes creating several entities in one tick awkward (`(rid, n)`
  keys).

Split them: `rid` as a monotonic counter, and an input `time(rid, ms)`.

### Modules don't deliver "shared components"

Modules are textual includes with one global namespace: no encapsulation, no qualified
names, no hidden relations, no parametric modules (no reusable session or rate-limiter
component over a caller-chosen relation). RESEARCH.md's founding goal is shared
components, and the module system is the weakest part of delivering it. Allowing a
single `partition` declaration over a single column is a similar limit.

## 3. Systems and runtime

### A write costs time proportional to the whole state

The state is one sorted list of facts. Each tick re-derives the entire next state
through the carry-over rules, and `Storage.write` diffs old against new over the full
list (`runtime/src/storage.ml:246`). The benchmark shows POST at 1,000 todos taking
47 µs against Rust's 11 ns (about 4,000×), and that ratio grows linearly; at a million
facts one write rebuilds and diffs a million facts. This is the main barrier to
production use, more than the constant factor on reads (13–45× Rust is fine for a
verified interpreter).

Incremental evaluation proved against `tick_spec` (already named in `bench/README.md`)
should come ahead of any new language feature. A middle step: when a state relation's
only `next` rules are "keep unless touched" plus "add these," recognize it as a delta and
apply it in O(Δ log n). The pattern is syntactically detectable and easy to prove.

### Durability caps throughput at about 100 writes per second

Each state-changing tick is its own `BEGIN IMMEDIATE … COMMIT` with full sync, measured
at about 10 ms in a container. The parallel scheduler already commits batches in order:
group commit (one transaction per committed batch, replies held until the fsync) would
multiply write throughput without changing semantics.

### The I/O layer is a prototype

- `Unix.select` (`server.ml:1253`) has a 1,024 file-descriptor ceiling on Linux, so a
  WebSocket game server (the flagship example) can't hold more than about 1,000
  connections, and `select` is O(n) per wakeup.
- Every HTTP response sends `Connection: close` (`server.ml:176`): no keep-alive, which
  inflates latency in every benchmark.
- No request body size limit or slow-client timeout was found in the request reader; one
  slow client can tie up the main loop.

This is all "trusted HTTP I/O," so it doesn't affect the proofs, but it decides whether
anyone can deploy. Replacing it with httpaf or another mature server (or a Rust front end
speaking the event protocol to the core) is cheap.

### Single node, state in RAM

The whole state sits in memory as a list; SQLite is a write-behind copy. No replication,
no failover. `distribution_via_partitions.md` points the right way (partitions as the
sharding unit), but today one machine's crash takes everything down.

### No schema migration

A changed declaration is refused, or with `--dev`, its table is dropped. For a language
whose selling point is invariants over persisted state, migration is where invariants
break in real systems, and ol has the tools to do it well: a
`migrate old_rel(...) => new_rel(...)` block, written as rules and proved to establish
the new properties from the old ones. Lamdera's Evergreen only checks types; ol could
prove invariants.

## 4. Platform gaps for "full web apps"

- **Request headers and cookies aren't exposed.** `EvHttp` carries method, target,
  content type and body only; the server parses headers but `inputs_of` drops them. So no
  cookies, no sessions, and no authentication other than secrets in URLs. This is the
  largest functional gap. Authorization ("a user only sees their own rows") is also where
  required-fact properties fit perfectly, so it would make a strong showcase.
- **No response headers:** no cache policy, CORS or Set-Cookie.
- **No floats or decimals:** money and geometry are hand-rolled fixed point.
- **No production observability:** no metrics endpoint, no structured logging of tick
  latency or re-run rates. The dev tools are excellent, but production needs numbers.

## 5. Documentation

- CALCULUS.md is stale and not valid UTF-8 (mojibake on the "3–9×" line). It still says
  "Strata are still written by hand," "Next step: automate outcome proofs," and "64–176×
  slower than Rust"; strata are now inferred, outcomes are proved, and the suite is at
  52.7×.
- LANGUAGE.md line 90 renders the string escapes wrong: a literal newline and tab appear
  where `\n` and `\t` should be.
- LANGUAGE.md (1,233 lines) is a reference, a tutorial and a design rationale at once.
  A short guide plus a reference would help outside readers.

## Priorities

1. **Close the spec gap:** show the core properties in `ol check`, and differentially
   test (or verify) the elaboration of `always`, `answers`, templates and `share`.
2. **Delta-based next state** for the common keep/replace pattern, plus group commit.
   Together these fix most of the write path.
3. **Records, enums and option types**, and `int` returning an option instead of 0.
4. **Headers, cookies and sessions**, with an authorization example built on
   required-fact properties.
5. **Separate `rid` from time.**
6. **Proved migrations.**
7. **A real HTTP/WebSocket front end:** epoll or kqueue, keep-alive, size limits.

The novelty report in `reports/` is right that the novelty is the combination. Overall,
the verification side is in better shape than the language and the runtime around it,
and for adoption the next year should go into those two rather than into more theorems.

## Tasks

Status (2026-10-25, worktree `critique-fixes`): checked tasks are done; see the Status lines for the rest.

One task per concern above, grouped by section. Each has an id, the work, and what
"done" means. The priority column refers to the list above (P1 is highest; "-" is
not on that list). Dependencies are noted where a task needs another first.

### Verification (section 1)

- [x] **V1. Show what was proved** (P1). Add `ol check --show-core`, which prints every
  elaborated property, key, `answers` and `eventually` in surface-like syntax next to the
  source line it came from.
  Done when: every outcome in `examples/` prints, and the output can be diffed in CI.
- [x] **V2. Differential tests for spec elaboration** (P1). Generate random surface
  programs and ticks; evaluate each surface property directly on the tick's facts and
  compare with the elaborated core property's verdict. Cover `always`, `always next`,
  `answers`, `page {}` `{for}`/`{if}` scoping, `share ... to viewer by`, `collect`.
  Done when: a test in `runtime/test/` runs it on thousands of cases and is in CI.
- [x] **V3. Verified elaboration of the specification sublanguage** (P1, after V2).
  Define the surface property language in Rocq and prove its translation to core
  properties preserves meaning (or check each translation by translation validation).
  Done when: "What is trusted" no longer needs the elaborator for the meaning of
  properties.
- [x] **V4. Watch for proof brittleness.** Record each proof's step count in the proof
  cache, and have `ol check` report proofs whose cost grew a lot since the last compile.
  Done when: a refactor that turns a cheap proof into an expensive one is flagged before
  it hits the budget.
- [x] **V5. Deterministic CI mode.** Add `ol check --deterministic` (or make `--strict`
  imply it): no wall-clock limit, the step budget only.
  Done when: the same program gives the same verdict on any machine and under any load.
- [x] **V6. Root causes first in cascading failures.** Track which failed keys and
  views were assumed by other failed proofs; show the root failures, and list the others
  as "follows from" under them.
  Done when: one broken key in a Friendzi-sized program prints one error with dependents
  folded underneath.
- [x] **V7. Safe HTML on the server.** Add a `html` type that only `escape`, template
  literals and `html` concatenation produce, and make `response` bodies with an HTML
  content type require it. Alternatively, let server programs use `page {}`-style
  templates that render to a string.
  Done when: forgetting `escape(title)` in `examples/todo/todo.ol` is a type error.
- [x] **V8. Exact integers in the browser.** Build `ol.js` with `zarith_stubs_js` (or an
  equivalent big-integer realization) and measure the size and speed cost; if too high,
  instead have the checker prove that every client integer stays within ±2^53.
  Done when: the trust table no longer has the "exact up to 2^53" caveat.

### Language design (section 2)

- [x] **L1. Records** (P3). Named fields for tuples (`(id: int, title: str)`) with
  `r.title` access, desugared to the existing nested tuples.
  Done when: `examples/todo/todo.ol` has no `.1.0`-style access.
- [x] **L2. Enums** (P3). Closed enum types (`type action = toggle | delete`), usable as
  column types, with literals checked against the declaration. Expose the core's sums.
  Teach the prover that an enum column takes one of finitely many values.
  Done when: mistyping a constructor is a type error, and stage/kind/action strings in
  the examples are enums.
- [x] **L3. Option type** (P3, after L2). `option<T>` with `none`/`some(x)` and a
  matching form in expressions.
  Done when: "nothing found" can be a value rather than a second rule over
  `not items(rid, _)`.
- [x] **L4. No silent defaults from partial operations** (P3). Make `int(str)` reject
  non-canonical input: either return `option<int>` (after L3) or become a relation
  `parse_int(s, n)` with no fact on failure. Decide the same for `/` and `%` by zero
  (relation, option, or a proof obligation that the divisor is non-zero).
  Done when: `int("abc")` and `int("12abc")` can no longer produce a number.
- [x] **L5. Text as UTF-8.** Validate UTF-8 at the input boundary (`inputs_of`, typed
  messages, port contracts). Add code-point operations (`length`, `code_points`) beside
  the byte ones, and document which is which.
  Done when: a 16-character limit can be stated in characters, and invalid UTF-8 never
  reaches a program.
- [x] **L6. Verified decoders for replies.** Let a `to net` contract declare the shape of
  its reply (JSON fields and types), decoded by a verified decoder into typed input
  facts, as `from client` does for messages.
  Done when: `examples/egress/ask.ol` reads a field of a JSON reply without `fold` over
  `chars`.
- [x] **L7. Multiset aggregates.** Add `count`, `sum`, `min` and `max` as head
  aggregates over solutions (not over a duplicate-free list), proved against the
  declarative semantics.
  Done when: summing equal prices across orders gives the right total without
  `seconds`.
- [x] **L8. Update sugar.** A form such as `replace R(key) with ...` or
  `update R(key) ...` that elaborates to the keep/change/delete rules and their
  `not touched` views, with the key proof following from its shape.
  Done when: the todo, voxel and epochs examples use it, and their state-key proofs get
  cheaper.
- [x] **L9. Separate identity from time** (P5). `rid` becomes a monotonic counter; time
  is an input `time(rid, ms)` from the wall clock. Migrate `eventually ... by` deadlines
  and `std/ws.ol`'s `now` to it.
  Done when: under 10,000 ticks per second, deadlines fire on wall-clock time, and ids
  don't encode creation times.
- [x] **L10. Real modules.** Qualified names, relations private to a module, and
  modules parameterized by relations (a rate limiter or session module over a
  caller-chosen relation).
  Done when: `std/` has at least one reusable component that its users instantiate
  rather than copy.
- [x] **L11. More than one partition.** Allow several `partition` declarations, or
  partitions over more than one column.
  Done when: a program can partition lobbies and players independently.

### Systems and runtime (section 3)

- [ ] **S1. Delta-based next state** (P2). Recognize state relations whose `next` rules
  are "keep unless touched" plus "add these," and apply each tick as a delta in
  O(Δ log n). Prove it equal to the full rebuild under `tick_spec`. Make `Storage.write`
  take the delta instead of diffing whole states.
  Done when: POST at 1,000 and at 1,000,000 todos cost about the same.
  Status: Left to the incremental-evaluation work (worktree `incr-eval`), not done here.
- [ ] **S2. Full incremental evaluation** (P2, after S1). Keep indexed state between
  ticks and process only changed facts through every stratum, proved against the
  declarative semantics.
  Done when: the suite's write benchmarks no longer scale with state size.
  Status: Left to the incremental-evaluation work (worktree `incr-eval`), not done here.
- [x] **S3. Group commit** (P2). Commit each batch of ticks the scheduler commits in one
  SQLite transaction, holding replies and messages until it is synced.
  Done when: `bench/par.sh` with SQLite shows several times today's ~100 writes per
  second, and `par_agrees.ml` still passes.
- [x] **S4. A real HTTP/WebSocket front end** (P7). Replace `select` with epoll/kqueue
  (or a library that uses them), support keep-alive, and add request size limits and
  timeouts for slow clients.
  Done when: the voxel server holds 10,000 WebSocket connections, and a slow client
  can't stall other requests.
- [x] **S5. Replication and failover.** Design and build replicas of the state (for
  example, log shipping of committed deltas after S1), with failover.
  Done when: killing the primary loses no committed tick.
- [ ] **S6. Distribution by partition** (after S5). Run partitions on different nodes,
  following `distribution_via_partitions.md`, with the same serial-run theorem.
  Done when: a partitioned program runs on two machines and `parcheck.ml` agrees with a
  serial run.
  Status: Partly done: remote tick workers (`ol worker`, `--remote-workers`) compute batches on other machines, committed by the verified scheduler; `parcheck` agrees across two containers. The state is not sharded: that needs a proof that local ticks on disjoint partitions commute (see distribution_via_partitions.md).
- [x] **S7. State larger than RAM.** Decide whether state must fit in memory. If not,
  keep cold relations in SQLite and page them in, behind the same verified interface.
  Done when: the limit is documented, or a benchmark runs with state larger than the
  heap.
  Status: Decided: state must fit in memory (about 200 bytes per small fact; LANGUAGE.md, `runtime/bench/statemem.ml`).
- [x] **S8. Proved migrations** (P6). A `migrate` block of rules from the old schema's
  relations to the new one's, proved to establish the new properties and keys from the
  old ones, and applied by `ol run` when the stored schema differs.
  Done when: adding a column to `todo` with a default value migrates a database without
  losing facts, and a migration that breaks a property is a compile error.

### Platform (section 4)

- [x] **P1. Headers, cookies and sessions** (P4). Expose request headers and cookies as
  input facts (`header(rid, name, value)`, `cookie(rid, name, value)`), with keys proved
  in `Platform.v` like `form`'s. Add egress sources for them, so a cookie can't leak
  through `to net` without being listed.
  Done when: a program can read a session cookie, and `to net` contracts treat headers
  as sources.
- [x] **P2. An authorization example** (P4, after P1). A multi-user app with sessions,
  where `always` properties with required facts prove that each user only sees their
  own rows.
  Done when: it is in `examples/` with the properties proved.
- [x] **P3. Response headers.** An output for response headers (cache policy, CORS,
  Set-Cookie), with the existing CR/LF check, and refusing headers the platform owns.
  Done when: a program can set a session cookie.
- [x] **P4. Decimals.** A fixed-point decimal type (or documented helpers in `std/`)
  for money.
  Done when: an example computes prices without hand-rolled scaling.
- [x] **P5. Production observability.** A metrics endpoint (tick latency, re-run rates,
  batch widths, commit times) and structured logs.
  Done when: a running server can be monitored without dev mode.

### Documentation (section 5)

- [x] **D1. Bring CALCULUS.md up to date.** Convert it to UTF-8, and update the stale
  lines about strata, outcome proofs and benchmark ratios.
  Done when: it is valid UTF-8 and agrees with LANGUAGE.md and `bench/README.md`.
- [x] **D2. Fix LANGUAGE.md line 90.** Show the string escapes as `\n`, `\t`, `\"` and
  `\\`.
- [x] **D3. Split LANGUAGE.md.** A short guide (writing a first app, and what is
  proved) and a reference (every construct, the platform relations, the trust table).
  Done when: a newcomer can run and change the todo app after reading the guide alone.

### Suggested order

1. Quick fixes: D1, D2, V5.
2. Trust in what is proved: V1, then V2, then V3.
3. Write path: S1, S3, then S2.
4. Types: L1, L2, L3, L4.
5. Web apps: P1, P3, P2, then L9.
6. Operations: S4, S8, P5.
7. Longer term: S5, S6, S7, L10, L6, and the rest.

## Second review: a GPT critique (2026-10-26)

A second outside review asked for six things. Each is done, on the branch
`critique-fixes`:

- [x] **G1. `--strict` covers served clients; the browser checks `checked`
  outcomes; the TypeScript client keeps ints exact.** A client tick that breaks a
  `checked` outcome is not applied (`olweb.ml`, `violations`). Generated
  TypeScript uses `Int = number | bigint`, and rows are keyed by wire text.
- [x] **G2. Mutation syntax with a required retention policy.** `add`, `update`,
  `upsert`, `delete`, `keep R.` / `rebuild R.` (required, once), `prefer delete|update
  R.`, no mixing with raw `next` rules, and `R#updated`, `R#deleted`, `R#missing` and
  `R#exists` for answers. `keep` is checked by the verified `Keep.keep_rule`
  (`Keep.tick_keeps`).
- [x] **G3. Typed routes and answered commands.** `route METH "/a/{x: T}" form(f: T)
  => name.` gives `name`, `name#bad` and `unrouted`, each with a generated, proved
  `answers`. `promise R(c) => next T(d).` ties a command's success to its effect (it
  is checked on every tick). Proving the route keys needed two prover upgrades:
  keys read through views (`Static.unfold_rules`), and congruence closure
  (`Props.theory_cc_sound`).
- [x] **G4. newtype, refine, enums with values, result, and exhaustive match.**
- [x] **G5. Aggregates and arithmetic.** Counts, and sums of nonnegative values,
  are proved nonnegative (`Props.agg_fold_ok`). Divisions whose divisor may be 0
  are warned about (`--strict` rejects them), and `safe_div` / `safe_mod` exist.
  `foreign S(c) references T(d).` is added.
- [x] **G6. A requirements report** (`ol check --report`), with warnings for what
  is undeclared. `runtime/test/requirements_checks.ml` breaks todo, notes and shop
  on purpose and checks that each break is caught. That work found two gaps in the
  examples: notes stated "only the owner deletes a note" only as a comment (it is
  now a proved property), and arena declared no reply for its requests.

What is still open:

- A break that the stated properties don't cover is not caught. Example: shop
  summing over a view of distinct prices instead of over the lines. Only what is
  stated is checked, and the report shows what is stated.
- `promise` and `foreign` are checked at run time, not proved. The static
  checker reads the tick's facts, not the next state.
- Proving keys through views costs time on synthetic worst cases. stress_12_3
  went from 0.33 s to 0.41 s (benchq headless, the machine under load); the
  examples are unchanged.
