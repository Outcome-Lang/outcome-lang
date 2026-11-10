# Where ol fits (2026-10-30)

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

Notes from a conversation about which software ol suits, which it doesn't, what the
best application for it is, and how its weak spots could be fixed without giving up
what it proves. Based on the language as of main `943c5b9`, the `--sandbox` and egress
work (`EGRESS_TODO.md`), terminol's check report, and the olr renderer
(`runtime/olr/README.md` on the `outcome-lang-renderer` worktree).

## Where ol is strong

The same traits came up for every application that fit:

- **Discrete events.** Work arrives as small, separate events (a request, a click, a
  timer, a message) and each changes a little of the state. Incremental ticks are why
  olr beats Chromium on hover (5.8 ms against 6.5) and keys (1.0 against 3.4).
- **Relational state.** Who owns what, what waits on what, which session has the
  focus. Joins, keys and aggregates are where both the evaluator and the checker do
  best.
- **Rules where a violation is expensive or can't be undone.** A double booking, keys
  sent to the wrong pane, a secret sent to the wrong host, a click through an
  invisible overlay. ol turns "never X" into a refused program instead of an incident.
- **Liveness with deadlines.** `eventually ... by ... on clock` (holds expire,
  worktrees finish, approvals get answered, reconnect windows close). Few languages
  can state this at all.
- **Authority and flow.** `own ... by`, keyed input routing, `to net` contracts proved
  by `theories/Flow.v`. Who may act and what may leave are unusually well covered.
- **Untrusted code.** `--sandbox` allows no foreign code (no ports, externs or
  widgets) and only declared, proved egress. Most runtimes contain untrusted code
  while it runs; ol constrains it before it runs.

## Where ol is weak

- **Sequential hot loops**: parsing a byte stream (the VT emulator in `std/term.ol`),
  layout written as folds over boxes in document order (olr).
- **Ticks that change everything**: full-screen redraws, opening a large dialog (olr's
  History dialog, about 750 elements, takes 130-220 ms where Chromium takes 13-21),
  physics where every position moves every frame.
- **No floats.** Values are integers, strings and booleans. Fixed point works for
  games, not for statistics.
- **Large batch jobs.** The tick evaluator is built for small changes to state, not a
  pass over hundreds of millions of rows.
- **Very large single programs.** Terminol is 557 relations, 2574 rules and 437 strata
  in one program, and its check warns "likely to give up" on `key attr(kind, key,
  name)` (predicted 6.66 s, from 665 rules) and `key node(kind, key)`.
- **Range and spatial joins** ("everything within r of p") have no index, so they are
  quadratic.

## Applications

### Good fits

| Application | Why it fits |
|---|---|
| **Bookings and reservations** (rooms, appointments, seats, loans) | No double booking is a key; holds resolve by a deadline (`eventually`); every request answered (routes, `#bad`); only the booker cancels (`own ... by`); "at most 3 active bookings per user" is an aggregate in an `always`. Availability is a view: `free(s) :- slot(s), not booking(s, _).` |
| **Access control and policy engines** | Permissions are recursive relations (direct, through a group, delegated), the classic Datalog use. "A revoked user never reads after revocation" is an `always next`. |
| **Turn-based multiplayer game servers** | A move is a tick from a typed `from client` message; legality, turn order and "every game ends" (move timer) are properties; a cheat is a refused tick. |
| **Ledgers and money movement** (wallets, escrow, payouts) | Balanced entries, no negative balances, a payout settles or reverses by a deadline; integers are exact (Zarith, in the browser too). Rounding and currency rules need care. |
| **Rate limiters, quotas, abuse filters** | Per-key counters over windows are aggregates over ticks (`std/ratelimit.ol`); they sit in front of everything else, which suits a proved per-tick bound. |
| **Workflow and approval engines** | State machines with deadlines and escalation ("approved by two people, never the requester, escalated after 48 h"); keyed state with `prefer`/`keep`. |
| **Moderation tools** | Visibility is a view over posts, bans and blocks; "a banned user's posts are never served", "every report resolved or escalated by a deadline". |

What they share: many small events, state that fits relations, and a short list of
promises that must never break. If the requirements can be written as "never X",
"always answers Y" and "Z happens within T", ol makes them compile-time checks.

### Realtime multiplayer games: partly

Poor as the simulation itself: no floats (fixed point is workable but vector maths is
awkward), range joins for "what is near me", a 16-33 ms tick budget with every entity
changing every tick.

Better than expected around it:

- **Determinism enables rollback and lockstep netcode.** A tick is a pure function of
  state and inputs, which C++ engines work hard to get.
- **One program on server and client.** The browser build (`runtime/play`) means
  prediction and the authoritative server can't disagree.
- **Proved per-tick cost bounds** are the frame-budget guarantee a realtime server
  wants.
- **Anti-cheat as properties**: speed and fire-rate limits make a hacked input a
  refused tick.
- Match lifecycle, scores, inventory, matchmaking and reconnect windows fit well.

Good targets: lockstep RTS or tactics, grid arenas, fixed-point racing, io-style games
with a few dozen players. For physics-heavy games, keep collision in an engine and let
ol hold the authoritative state and validate what the engine reports. The best demo
would be a deterministic grid arena with rollback, in the browser.

### Multi-tenant hosting with `--sandbox`: promising, blocked on cost

Already there: no foreign code in a sandboxed program (`elab.ml`, the sandbox checks);
egress only through `to net` contracts (`Flow.v`); secrets granted per host (`--secret
NAME=HOST`); a CSP sandbox on pages, which may only load from and link to their own
server; no run-time checked outcomes, so whether a tick commits can't leak a secret; a
core proved in Rocq; state as relations, easy to meter, snapshot and move.

The pitch is admission at upload: "worst tick W, at most N rows per user, talks only to
api.stripe.com with an order id: fits the $5 plan", priced by the proved bound, with
the report published to the tenant's own users.

What blocks it:

1. **Per-tick CPU.** `Server.fuel ()` is `max_int` in a sandbox, because running out
   of fuel rolls a tick back, which would be a covert channel. Since `b4cc019` (cost
   bounds merged into main) the sandbox computes a proved bound W at startup
   (`CostCheck.sandbox_tick`) and refuses to start past `--tick-limit`. What is left:
   W is large for real apps (about 1.6e11 steps, 50 to 100 s, for the notes example at
   the default limits), so it caps the worst case but doesn't yet make it cheap.
2. **State growth.** The sandbox has a state quota (`--state-facts`) and `limit r n.`
   caps per relation; a storage quota on disk is still needed.
3. **Compiling is an attack surface.** Proofs run on code the tenant wrote, so set
   `--proof-secs` and `--check-budget` per tenant and compile in a separate,
   resource-limited process (a sandbox also skips the proof cache).
4. **The two items in `EGRESS_TODO.md`**: the net port's own check of secret grants,
   and data that comes back through the program's own client.
5. **Only the core is verified.** Parser, elaborator, HTTP server and SQLite layer
   are not, so keep a process (or container) per tenant or per trust tier.
6. Edge rate limits, egress rate limits (a contract says what may be sent, not how
   often), per-tenant logs and metrics, live upgrades (`ol replay --against`).

Order: tighter bounds (the levers `ol check --tick-bound` suggests), then disk quotas, then a small control plane
that compiles in a jail, reads the report, admits against a plan, and runs each tenant
as its own `ol run --sandbox` behind a router. Nothing becomes core until it is proved
in Rocq, and that applies here: the cost bounds must be proved, not just tested, before
anyone sells guarantees on them.

### Proving things about Rust, Python and other runtimes

ol can't prove a Python function correct; that would need Python's semantics in the
checker. Ways its guarantees can still reach foreign code, weakest and cheapest first:

1. **ol as a monitor.** Record the foreign system's events as ticks and run them
   through an ol program of its rules (`ol replay`, `ol fuzz` with both systems on the
   same inputs). Catches violations, doesn't rule them out. The xterm conformance work
   was this.
2. **Learn the model, prove it, monitor conformance.** popper-synth learns ol view
   rules from example ticks; prove properties of the learned model, then run (1).
3. **Assume-guarantee at the boundary.** Ports already do this: a message that breaks
   its contract is dropped on entry (`Platform.inputs_of`). ol's proofs hold if the
   environment keeps its contracts, and the contracts are enforced.
4. **ol as the core, the host language as the shell.** Rules and state in ol; I/O and
   glue in Rust or Python, embedding the wasm build (wasmtime) or the OCaml core over a
   C ABI. `ol gen ts` exists; generated Rust or Python bindings, ideally via Rocq
   extraction, would make this correct by construction. The most practical route.
5. **Refinement proofs.** Translate a small, critical piece of Rust into Rocq (Aeneas
   has had a Coq backend; Verus and Creusot are alternatives) and prove it refines the
   ol program. Expensive; Python has no such route.

Use (4) for new code, (3) wherever ol meets a foreign service, (1) for legacy, and (5)
for a few crown jewels.

### Terminol

The orchestration (worktrees through Creating and Removing, sessions, tabs, the board,
git operations, stuck detection, modals) is the best fit seen so far: many concurrent
sessions, irreversible actions, liveness rules. Properties worth writing explicitly:

- **Keys go only to the focused session.** Typing a password or `git push --force`
  into the wrong pane is the worst bug a terminal can have.
- **Nothing stays stuck.** The inferred `stuck_wt`, `stuck_wait` and `stuck_tab_rec`
  are hand-built detectors; `eventually ... by ... on clock` would make them proofs.
- **Ordering**, like "a worktree delete waits for its pty to stop" (already in ol).
- **Output is never dropped.**

Strained: the VT emulator (latency under about 10 ms for an echo, tens of MB/s for
`cat`, full-screen redraws), the grid drawn as `node`/`attr` facts, and the checker's
scale on one big program.

Next steps: split terminol into modules or instances (emulator, editor, board, session
manager) with typed messages, so each is proved alone; run the emulator page-side in
wasm (the remaining "evaluator for page-side programs" phase, mostly done by
`runtime/play`); measure echo latency and redraw throughput through benchq, and if the
ol emulator misses the bar, keep it as the conformance oracle and draw from a small
documented primitive (as olr already does with `desktop/vt.ml`).

### olr, the renderer

Strong:

- **What it proves**: a click reaches the app only on a clickable element the button
  went down on; typed text goes only to the focused field; the hit box lies inside
  every clip above it; everything drawn starts inside the window. Together that is
  close to a proof against clickjacking and misrouted input, which no browser offers.
- **Selectors and the cascade are Datalog**: right-to-left matching as joins, the
  cascade as the highest (importance, specificity, order), style sharing.
- **Interaction is faster than Chromium**, and the trusted part is a small rasterizer.

Strained:

- **Layout is sequential passes written as folds**, which is why large updates are
  about ten times slower than Chromium.
- **CSS is endless**, and pixel parity with Chromium is a treadmill.
- **Layout itself is tested, not proved.** No CSS semantics exist in Rocq; the proofs
  are about interaction and containment.
- **`olr.ol` is one 4208-line file.**

Next steps:

- **Define the CSS ol pages may use** and have `ol build` flag anything outside it.
  olr only draws ol apps' own pages, not the web, so the input is under our control.
- **Virtualize terminol's large lists** (History draws 750 elements, about 30 visible)
  before structural work.
- **If something leaves the relational evaluator, make it layout**, via generated
  code or a documented primitive; keep cascade, hit testing, focus and routing in
  proved ol.
- **Split `olr.ol` along its own sections**, so the input half, which holds most of
  the guarantees, can be checked alone.

### Data science: the layer analysis trusts, not the analysis

Poor fit for analysis and modelling: no floats, no columnar engine, proofs get in the
way of exploration, no ecosystem (Parquet, pandas, plotting, ML).

Good fit for:

1. **Data contracts in pipelines**: keys and `always` as uniqueness, referential
   integrity, "amounts never negative", "each event counted once", where dbt tests and
   Great Expectations only sample.
2. **Feature definitions shared by training and serving**: one ol program produces
   both, and incremental evaluation keeps live features up to date.
3. **Privacy flow**: the analysis behind `Flow.v` could prove "email never reaches this
   export or model input" or "this dashboard sees only aggregates over k or more users".
4. **Experiment assignment**: one arm per user (a key), assignment never changes
   (`always next`), exposure logged before the outcome.
5. **Exact metrics and recursive queries**: counts, money, funnels, reachability,
   attribution chains, org charts.

To widen the fit: exact rationals on Zarith, Arrow/Parquet in and out, and compiling ol
views to SQL or DuckDB for batch runs with the proofs kept at the ol level.

## The best application: a control plane for AI agents

The layer that decides what agents may do: which commands run, which files they touch,
what leaves the machine, what needs a human's approval, what must finish by when. It
uses every strength above and almost none of the weaknesses.

| What agent control needs | What ol already has |
|---|---|
| Agents are untrusted programs | `--sandbox`: no ports, no widgets, egress only through contracts |
| "Secrets go only to their granted host", "repo contents never reach that API" | `to net` contracts proved by `Flow.v`; `--secret NAME=HOST` |
| "Never push to main or delete a worktree without approval" | `always` and checked outcomes over typed tool-call messages |
| "Every approval is answered or expires by a deadline"; "no agent stays stuck" | `eventually ... by ... on clock`; terminol's `stuck_*` detectors made into proofs |
| "Only the owning session acts on its worktree"; "keys go only to the focused agent" | `own ... by`, keyed input routing, olr's input proofs |
| Spend and rate budgets per agent | `std/ratelimit.ol`; proved per-tick cost bounds (`CostCheck.sandbox_tick`) |
| An audit of what happened | deterministic ticks and `ol replay` |
| Little computation | tool calls are small, infrequent events: no hot loops, no floats |

Terminol is already part of the way there: it runs Claude and Codex sessions
(`session_report(id, kind, sid)`), tracks worktrees, detects stuck agents and routes
input, and olr proves where keystrokes go. The control plane would make that an
explicit policy program that every tool call goes through.

Runners-up: bookings and workflows (safe and easy to explain, but crowded, with a
modest payoff from proofs); multi-tenant hosting (blocked on cost bounds, and agents
are tenants anyway); terminol and olr as proving grounds that feed the control plane.

First steps:

1. Bring the sandbox's tick bound down for real programs (cost bounds are on main
   since `b4cc019`; W is still around 1e11 steps at the default limits).
2. Close the two items in `EGRESS_TODO.md`.
3. Write a policy module in `std/` (tool calls as typed `from` messages, approvals
   with deadlines, egress contracts) and run terminol's agents through it.

The demo: an agent asks to push, the request goes to a human, and the report shows it
could not have pushed anywhere else.

## Fixing the weak spots without losing the proofs

The proofs are about meaning: the checker proves properties of the rules, and the Rocq
core defines what a tick computes. Any faster way of running a program that is proved
to compute the same ticks keeps every guarantee. So the rule is: **change the
execution, prove it equal to the semantics, leave the semantics alone.**

| Weakness | Way forward | What the proof reuses |
|---|---|---|
| Sequential hot loops | **Proved compilation to native loops**: genm (`be05709`, "next state from candidates, proved"). The proof is for the compiler, once, not per program, as in CompCert. | the core's semantics |
| Ticks that change everything | **Choose evaluation per stratum and per tick** (incremental against full recompute) with a cost model; columnar storage for wide relations (the M1-M3 representation work). | both compute the same fixpoint |
| No floats | **Floats quarantined by flow analysis**: a float type the analysis behind `Flow.v` keeps away from keys, properties, ownership and egress contracts except through explicit conversions (`round`, comparison with a declared bound, `clamp`). **Exact rationals** on Zarith for money and means. | `Flow.v` |
| Large batch jobs | **Views compiled to proved columnar plans** (joins, group-bys, scans). Shortcut: emit SQL for DuckDB and list DuckDB under "What is trusted". | the core's semantics |
| Very large programs | **Modules with contract interfaces**: each module states what it assumes of its inputs and guarantees of its outputs, its proofs use only those, and composing modules checks one's guarantees cover the next one's assumptions. Proof cost grows with module size, not total size. | contracts on ports, typed messages, instances |
| Range and spatial joins | **Range indexes as a core operator**, with a Rocq proof that the indexed join equals the naive one. | the join semantics |
| Code that stays foreign | **Small trusted primitives with contracts at the boundary**, documented in LANGUAGE.md's "What is trusted", like ports and `desktop/vt.ml`. | port contracts |

Order:

1. Proved code generation. It fixes the most and is under way.
2. Per-stratum strategy and columnar storage. The proofs are cheap.
3. Module contracts. They unblock terminol and olr now, and every large program
   later.
4. Quarantined floats and exact rationals. These open up games and data science.
5. Range indexes and vectorized batch plans, when a user needs them.

The cost is proof work in Rocq, and nothing becomes default until it is proved, so
proofs set the pace. Prefer the features whose proofs reuse what exists (fixpoint
semantics, `Flow.v`, port contracts); code generation is the one large investment
worth making ahead of them.

## Could ol cover most kinds of software?

Most software is a system that reacts to events, keeps state, and talks to the
outside world; ol's model (a deterministic tick over relational state, with effects at
the boundary) fits all of it. Most of the gaps above are about execution, not meaning,
and close with proved execution strategies. The parts that stay outside are mostly
numeric kernels (graphics, signal processing, ML training, physics), drivers and
kernels, and code whose value is in a foreign ecosystem. Even there ol can hold the
system's rules and treat the kernel as a contracted primitive. The realistic end state
is ol as the language for a system's state, rules and effects, which covers most
application software, with numeric kernels kept as small documented primitives, the
way a browser keeps its rasterizer.
