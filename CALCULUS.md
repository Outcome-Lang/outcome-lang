# The core calculus (v0 draft)

Working name: **OC** (Outcome Core). The surface language desugars into this. Everything
here is meant to be formalized in Rocq (`theories/`).

## Design principles

1. **A program states facts that must hold, not steps.** The central construct is a
   *rule*: "a `response(id, 200, body)` exists whenever a `request(id, GET, path)` exists and
   `page(path, body)` exists". How it is computed (join order, indexes, incremental
   maintenance, threads) is the compiler's job.
2. **All state is relations; all I/O is relations.** A web server, a proxy and an app differ
   only in which relations their *platform* fills in and drains. That is the "shared
   components" story: a proxy is a server whose outputs include requests to upstreams.
3. **Time is explicit and discrete** (after Dedalus). A program reacts to a batch of input
   facts in a *tick*. Nothing persists unless a rule says it carries over to the next tick.
4. **Everything inside a tick is total and deterministic.** The tick is a pure Rocq
   function `State -> Inputs -> State * Outputs`. Nondeterminism (network timing, clocks,
   ordering of requests) lives only in the platform.
5. **No references, no pointers, no mutation** in the language. Memory safety is a
   property of the runtime, not something programs can break.

## Layer 1: types and values

```
τ ::= unit | bool | int | str | τ × τ | τ + τ | list τ
v ::= () | true | false | n | "s" | (v, v) | inl v | inr v | [v, ...]
```

Records, enums and options are surface sugar over products and sums.
(`option τ = unit + τ`.) Maps are relations, not values.

## Layer 2: pure expressions

First-order and total: no lambdas, no general recursion. Lists are consumed with `fold`
(structural recursion), so every expression terminates.

```
e ::= x | v | op(e, ...) | (e, e) | fst e | snd e | inl e | inr e
    | case e of inl x => e | inr y => e
    | if e then e else e | let x = e in e
    | nil | cons e e | fold e from e with (x, acc) => e
```

`op` covers arithmetic, comparison, equality, boolean ops, string concat/length/prefix.
Typing: `Γ ⊢ e : τ`. **Theorem (type soundness):** if `Γ ⊢ e : τ` and the environment
matches `Γ`, then `eval e` returns a value of type `τ` (it never gets stuck).

## Layer 3: relations and rules

Each relation is declared with a column type and a role:

| role | filled by | meaning |
|---|---|---|
| `input`  | platform | events arriving this tick (requests, upstream replies, timers) |
| `state`  | previous tick | facts carried over |
| `derived`| rules, this tick | views, intermediate results |
| `output` | rules, this tick | handed to the platform (responses, outgoing requests, logs) |

A rule:

```
H(e1, ..., en)  @when  :-  L1, ..., Lk
when ::= now | next
L    ::= R(x1, ..., xm)        positive atom (binds variables)
       | not R(x1, ..., xm)    negation (all variables already bound)
       | x = e                 bind a computed value
       | guard e               boolean filter
```

- `@now` rules derive facts in the current tick. `@next` rules derive facts for the
  *next* tick's state (this is how persistence and updates work:
  `user(u) @next :- user(u), not deleted(u)`).
- **Range restriction (checked):** every variable is bound by a positive atom or a `=`
  before it is used, reading left to right. Head expressions only use bound variables.
- **Stratification (checked):** in the dependency graph of `@now` rules, no cycle passes
  through a negation, and no cycle passes through a rule that *creates* values
  (`x = e` feeding the head). Hence each tick only ever derives finitely many facts and
  the fixpoint terminates. Recursion that copies values (reachability, role
  hierarchies) is fine; recursion that counts upward must go through `@next`.
- Aggregation: a head may end with `collect(e)` (see "Aggregation" below).

## Layer 4: ticks and runs

```
tick : Prog -> State -> Inputs -> State * Outputs
tick P S I =
  let D  = lfp_stratified(now-rules of P, S ∪ I)   (* finite, deterministic *)
  let O  = facts of output relations in D
  let S' = facts derived by next-rules of P from D
  in (S', O)
```

A *run* is the sequence of ticks driven by a platform. Formally the program denotes an
interaction tree: `forever (inputs <- trigger Recv;; let (s', o) := tick ... ;; trigger (Emit o))`.
That is where ITrees and network/fault models come in later.

**Fresh identities** come from the platform: every input event carries a unique id
(request id, timer id). New entities are named by the id of the event that created them,
so the language never needs a global counter.

## Layer 5: outcomes the checker understands

Beyond rules (which already *are* outcomes), programs can state properties:

- `never Q` (denial constraint): query `Q` is empty in every reachable tick. Proved
  inductively: holds initially, and `tick` preserves it.
- `key R(k1, ..., kj)` (functional dependency): at most one fact per key. Typical use:
  each request gets at most one response.
- `answers R by O` (coverage): every `R` fact in a tick yields a matching `O` fact.
  Together with `key`, "every request gets exactly one response".
- Later: liveness across ticks ("every upstream request is eventually answered or times
  out"), under platform fairness assumptions, in the style of Anvil.

## Examples (core syntax)

Static web server:
```
input  request(id: int, method: str, path: str)
state  page(path: str, body: str)
output response(id: int, status: int, body: str)

response(id, 200, b) @now :- request(id, m, p), guard m == "GET", page(p, b).
has_page(p)          @now :- page(p, b).
response(id, 404, "") @now :- request(id, m, p), not has_page(p).
page(p, b)           @next :- page(p, b).

key     response(id)
answers request(id, _, _) by response(id, _, _)    (* fails: POST to an existing page *)
```
The checker would reject the coverage claim: a `POST` to an existing page gets no
response. That kind of mistake is exactly what this design should catch statically.

Reverse proxy:
```
input  request(id, method, path)          input  reply(id, status, body)
input  timeout(id)
output forward(upstream, id, method, path)
output response(id, status, body)
state  pending(id)

forward("api", id, m, p) @now  :- request(id, m, p), guard starts_with(p, "/api/").
pending(id)              @next :- forward(u, id, m, p).
pending(id)              @next :- pending(id), not done(id).
done(id)                 @now  :- reply(id, s, b).
done(id)                 @now  :- timeout(id).
response(id, s, b)       @now  :- pending(id), reply(id, s, b).
response(id, 504, "")    @now  :- pending(id), timeout(id), not reply(id, _, _).
```

## Rocq formalization (status)

Build: `bash build.sh` (runs Rocq 9.0 in the `rocq/rocq-prover:9.0` Docker image).
`bash check.sh file.v` compiles one extra file against the library (for `Show`/`Print`).
Every theorem below is axiom-free (`Print Assumptions` reports a closed context), and the
sources contain no `Admitted`.

| file | content | main results |
|---|---|---|
| `theories/Types.v` | `ty`, `value`, value typing | decidable equality, canonical forms |
| `theories/Order.v` | total order on values, canonical sorted lists | `value_cmp` is a strict total order; `sorted_unique`: a set has exactly one strictly sorted list |
| `theories/Expr.v` | expressions (incl. `show`, `escape`), type checker, `eval` | `eval_sound`: well-typed expressions always evaluate, to a value of their type. `escape_no_lt`: escaped text never contains `<` |
| `theories/Rules.v` | rules, programs, checker (`check_rule`, `strat_ok`, `wf_prog`), evaluator (`eval_body`, `apply_rule`, `saturate`, `run_strata`, `tick`) | (definitions) |
| `theories/Safety.v` | | `tick_sound`: well-typed state and outputs, right roles. `head_total`: no silently dropped solutions |
| `theories/Semantics.v` | declarative semantics: `holds`, `consequence` (plain and aggregating rules), `least_model`, `strata_model`, `tick_spec` | `apply_rule_iff`: one evaluator round = exactly the rule's consequences. `saturate_least_model`: the evaluator's fixpoint is the least model. `least_model_supported`: every derived fact has a reason. `tick_correct`: `tick` meets `tick_spec`. `tick_spec_functional`: the spec determines the next state and outputs uniquely |
| `theories/Termination.v` | finite `universe` of derivable facts | `tick_terminates`: some fuel makes every tick of a checked program succeed. `tick_fuel_mono`: more fuel never changes the result |
| `theories/Outcomes.v` | `key_holds`, `answers_holds`, `never_holds`; executable `key_check`, `answers_check`, `never_check`; runs (`reachable`) | checkers decide their properties exactly (`*_check_correct`); `invariant_principle` for runs |
| `examples/Examples.v` | static server and reverse proxy | checker accepts/rejects the right programs; concrete ticks |
| `examples/ServerProof.v` | server fixed with a 405 rule | `server2_exactly_one`: for **every** state and input batch, each request gets exactly one response. `server2_always_answers`: the same on every run |
| `theories/Parallel.v` | a batch of ticks run on one state and committed in `rid` order (`step`, `commit_count`) | `commit_serial`: the committed results are exactly those of a serial run. `commit_progress`: every batch commits a tick. `serial_outputs`, `commit_outputs`: each committed tick is a tick of a reachable state |
| `theories/Partition.v` | partitioned state: local rules and ticks (`rule_local`, `proj_head`, `tick_local`), a tick brought up to date on the partitions that changed (`dirty`, `proj_out`, `resolve`), the scheduler (`sched`) | `tick_part`, `run_part`, `tick_decompose`: a local tick restricted to a partition is the tick of the state restricted to it. `proj_facts`, `patch_out`: outputs made from one partition without naming it. `resolve_correct`: the brought-up-to-date tick is the tick on the current state. `sched_serial`, `sched_outputs`: a batch commits a serial run |
| `theories/Props.v` | the property checker (`props_ok`, `inv_check`): a decision procedure for booleans, equalities, congruence and linear integer arithmetic | properties hold of every fact of every reachable tick |
| `theories/Surface.v` | the surface language of properties (operators as written, function calls, `_` columns, required facts), its meaning (`seval`, `sprop_holds`), and its translation to the core (`sxtr`, `tr_sprop`, `tr_cols`) | `tr_eval`: a translated expression has the surface value in any environment. `tr_sprop_ok`: a translated property holds exactly when the surface one does. `tr_key_ok`: key and answers columns are the ones named. `seval_mono` |
| `theories/Temporal.v` | `always next` (`next_ok`) | `reach_next`: every new state fact relates to the tick that made it as stated |
| `theories/Static.v` | keys (`derived_keys_ok`, `state_keys_ok`) | `tick_keys`: one tick from a state with the state's keys has the keys of views and outputs on its facts (those `run_strata` computes) and the state's on its next state. `reach_keys`: on every run from a checked initial state, every reachable state and every tick has them |
| `theories/Answers.v` | `answers ... by` (`answers_ok`) | `tick_answers`: in one tick's facts, every fact of the source has a target fact. `reach_answers`: the same for every tick of every run |
| `theories/Live.v` | `eventually` certificates (`lcheck`) | `eventually_met`: on a run of committed ticks that contains a trigger tick at or past the deadline, a goal is made by that tick (that such a tick comes is the platform's clock, not proved) |
| `theories/Platform.v` | input facts from raw events (`inputs_of`), port contracts | `reach_ev_props`, `reach_ev_outputs`, `platform_keys_hold`, `inputs_inv` |
| `theories/Protocol.v` | the typed message codec | `decode_encode`, `encode_decode`, `decode_typed` |
| `theories/Json.v` | the JSON decoder for `to net` replies | `json_get_typed`, `json_get_spec`, `json_get_enc` |
| `theories/Replica.v` | shared state and its client copies | `replica_correct`, `replica_props`, `scoped_correct`, `scoped_props`, `import_sound` |
| `theories/Cache.v` | proof obligations on slices of a program | a sliced obligation holds exactly when it holds of the whole program |
| `theories/Flow.v` | outbound contracts (`flow_check`) | `flow_check_sound`: requests depend only on what their contract lists |
| `extraction/Extract.v` | extracts `wf_prog`, `tick`, the checkers and the monitors to `runtime/core/oc_core.ml` | |

LANGUAGE.md's "What is trusted" table lists what each part of the runtime relies on.

### What the server proof assumes

These are the platform contract, and they are exactly what the proof needed:

- inputs contain only `request` facts, well typed, with unique request ids;
- the state contains only `page` facts, well typed, with at most one body per path.

The second one matters. Without it, a GET to a path with two bodies gets two 200
responses. The proof surfaced that assumption; the run-level theorem shows the server
itself preserves it.

### Aggregation

A rule may end its head with `collect(e)`: it groups the body's solutions by the other
head arguments and gives each group the unique strictly sorted list of its `e` values
(`agg_consequence`). Aggregating rules count as value-creating, so they may only read
earlier strata. All theorems above cover them.

### Changes to the language made along the way

- `x = e` may not rebind a variable that is already bound. That makes "an assignment of
  values to variables" a sound reading of a rule body.
- `tick` builds its starting database duplicate-free (needed for the termination bound).
- Strata are inferred by the (untrusted) compiler, and the verified checker re-checks
  them (`strat_ok`).

## Compiler and runtime

See [LANGUAGE.md](LANGUAGE.md). `runtime/` holds the OCaml compiler (`ol check`) and HTTP
runtime (`ol run`); `examples/todo/todo.ol` is a working todo web app.

## Next steps

Outcome proofs are automated (keys, properties, `answers`, `always next` and
`eventually` are proved by verified checkers at compile time), and outbound HTTP is done
(`to net`, `theories/Flow.v`). The open work is tracked in
[research_notes/language_critique.md](research_notes/language_critique.md) ("Tasks").
The largest items:

1. **Performance.** See [bench/README.md](bench/README.md): proved optimizations brought
   the six-benchmark suite to 52.7× hand-written Rust (geometric mean). Incremental
   ticks (state map and derived facts kept across ticks, unchanged strata skipped, the
   next state as a delta) are proved against `tick` (`IncrProof.itick_spec`,
   research_notes/incremental_evaluation.md) and on by default. Next: fact-level
   recursive deltas and partitioned primary storage. Non-recursive computed heads
   and single-rule aggregates now have proved fact/group maintenance (`Ivm.v`).
2. **Platform:** cookies, sessions and headers are implemented. Outbound HTTP's contracts
   (`theories/Flow.v`) are proved about ticks that commit; only `--sandbox` keeps
   rollbacks from depending on secrets (see LANGUAGE.md).
3. **The proxy:** `examples/ProxyProof.v` proves across arbitrary runs that
   every response refers to a request forwarded on an earlier tick. Eventual
   responses still require an upstream/timeout assumption; an ITree model is open.

The source-by-source status, including unfinished research milestones, is in
[the future-work audit](docs/future-work-audit.md).
