# Distribution through partitions: notes

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

These notes describe the sharded-runtime proposal (2026-10-24). Remote workers already
exist; they do not shard state. A state-commutation theorem was added on 2026-10-30;
the remaining model and runtime steps below are still open.

## What already carries over

- **Ticks are deterministic**: a tick is a pure function of (state, inputs). A partition
  can be replicated by replicating its input log and replaying it (state machine
  replication), with no hand-written state machine.
- **Sharding**: `tick_decompose` / `tick_part` (theories/Partition.v): a local tick
  restricted to a set of partitions is the tick of the state restricted to them. A node
  holding some partitions plus the global facts computes exactly what the whole server
  would for them.
- **Routing**: `tick_local` decides which ticks one shard can run alone.
- **Moving slices**: `Replica.scoped_correct` already proves that a copy kept current
  by diffs is exactly its slice. The same machinery can move a partition between nodes
  or keep a read replica.
- **Serial equivalence**: `Parallel.v` and `Partition.resolve` prove parallel ticks
  commit what a serial run would. Distribution makes the same claim with latency.

## The missing lemma

`Commutation.local_ticks_commute` now proves state commutation from `tick_part`,
with explicit, disjoint write sets. Both ticks must preserve global state and
partitions outside their write set, before and after the other tick. Locality alone
does not imply this: a local rule can update every partition even with no inputs.
The scheduler still needs to establish these frame conditions and account for output
ordering. The theorem does not establish message delivery or a replicated-log protocol.

## Hard parts

1. **Global facts and non-local ticks** need a sequencer (a replicated log) that
   shards apply in order. Friendzi's join reads across partitions (`not at(c, _, _)`),
   and lobby codes must be unique everywhere, so its busiest early event is global. The
   checker could warn when a rule makes a kind of tick global.
2. **A network model**: the proofs are about ticks, not lost, duplicated or delayed
   messages. Safety per partition survives log replication; liveness (`Live.v`'s
   deadlines on clock ticks) does not without assumptions. Verdi's verified Raft is in
   Coq (RESEARCH.md) and may be reusable.
3. **Clocks and ids**: rids are milliseconds and unique forever; across nodes they
   need a node component, and deadlines meet clock skew.
4. **Routing connections**: a connection's lobby is found through `at(c, l, _)`, which
   is state. A gateway needs a directory, or a routing key in each message.

## Beyond sharding: coordination-free rules

CALM (Bloom, Dedalus; RESEARCH.md): monotonic rules need no coordination; only
negation and aggregation do. The checker could classify rules and prove some ticks
coordination-free even across partitions. With proved outcomes kept across the
distribution, this combination looks new (Hydro has no outcome proofs).

## A path

1. Prove commutation of local ticks on disjoint partitions.
2. A sharded runtime model in Rocq: shards run local ticks, a sequencer orders global
   ones; prove serial equivalence.
3. A multi-process runtime: partition ownership, slice migration.
4. Fault tolerance: a replicated input log per shard.
5. CALM-style monotonicity analysis in the checker.

Steps 1 and 2 are Rocq work on top of Partition.v, with no networking: the cheap test of
whether the idea holds.
