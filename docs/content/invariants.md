# Invariants and guarantees

A contract is useful only if you know where it is enforced. OL separates proofs about the rules from validation at an input boundary and monitoring of a committed state. The playground displays the compiler's actual report, including warnings and limitations.

## What each contract promises

| Contract | When enforced | Failure behavior |
| --- | --- | --- |
| Types, exhaustive matches, stratification | Compilation | Program rejected |
| `always`, refinement construction | Compilation | Unproved obligation rejects the program |
| `key`, `answers` | Compilation | Unproved uniqueness or coverage rejects the program |
| `checked` on an input | Before a tick evaluates | Entire input batch rejected; state stays unchanged |
| `checked key`, `checked answers` | Proved if possible; otherwise per tick | Violating tick rolled back |
| `foreign`, `promise` | Next-state monitor | Violating tick rolled back |
| `own` | Compilation plus generated retention rules | Missing owner proof rejects program; owned state disappears with owner |
| `limit` | Commit boundary | Tick exceeding the limit rejected by the host |
| `eventually` | Compilation, under the stated progress conditions | Unproved liveness rejected |

## A proof covers reachable states

State proofs start from checked `init` facts. Every transition preserves the invariant, so induction covers every reachable state. A server also validates stored state when loading it. A new property can therefore reject an old database even if the program compiles.

Rules read the current state. Their `next` facts become the next state together. A value written this tick is not automatically visible to other ordinary rules in the same tick. Read a view describing the write, or use the explicit next-state and ownership mechanisms.

## Keys and answers work together

An answer obligation is existence: every source fact has at least one matching target. A key is uniqueness within a relation. Declaring one does not imply the other. Multiple target relations and route-generated obligations have their own checks; inspect the actual report instead of assuming that any single `key` proves exactly one response across every possible output.

## A failed proof is not always a reachable bug

The checker reasons about equalities, facts, linear arithmetic and selected modular properties. It can evaluate opaque operations on constants and use congruence for equal arguments. It does not understand arbitrary relationships between folds, aggregate results, nonlinear products or cryptographic operations. A counterexample confirmed by execution is stronger evidence than a case the checker merely could not exclude.

Fix an actual missing guard. For a limitation, expose a useful property in an intermediate view, simplify the proof, or explicitly choose a monitored outcome where that is acceptable. A proof budget being exhausted is never success. `--strict` rejects unproved monitored outcomes and division warnings.

## Trust and host boundaries

The browser runs the real parser, compiler, verified checkers and evaluator compiled to WebAssembly or JavaScript. It does not start an HTTP server, access SQLite, spawn native processes or contact an outbound service. Platform demos feed explicit facts and show the program's resulting outputs. Those demos test the OL rules; they do not establish persistence, network delivery, process isolation, authentication by another service, or concurrent scheduling.

Read [What is trusted](#/ref-what-is-trusted) for the implementation's exact trust boundary and [Generated code](#/ref-generated-code) for the status of alternative execution paths. The calculus document is included as a historical design reference; the current language reference takes precedence over its draft syntax.
