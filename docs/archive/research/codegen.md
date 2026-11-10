# A proved code generator: GIR

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

Status (2026-10-26): M1, M4 and the first part of M5 proved.
`GirProof.gen_run_spec` (a tick through the generated program),
`GirCarried.genc_tick_spec`, `genc_load_spec`, `genc_dump_spec` (ticks on
state carried as the generated code's own tables), `GirInPlace.genh_tick_spec`
(carried tables updated in place, functionally) and
`GirFrame.genh_inplace_spec` (the same with the carried tables as heap
locations: the frame) have no admits, and `Print Assumptions` of each is
"Closed under the global context". Generated code is still opt-in only
(`OL_GEN`): the printer and runtime it runs through are trusted, not proved,
so nothing on a default path uses it.

## Design

- **Target language: GIR** (`theories/Gir.v`). A small first-order functional
  language whose values mirror the OCaml values it prints to: machine
  integers, booleans, strings, tuples (fixed-layout rows), `Either`, OCaml
  lists, immutable arrays, and boxed ol values at the edges. Its semantics
  `geval` is a total, structurally recursive Rocq function: loops run over a
  list, an index range, or a bounded number of rounds (`XWhile`, whose bound
  running out is a bail). `None` is a bail: the caller falls back to the
  proved interpreter.
- **Generator** (`theories/GirGen.v`, `gen`): one GIR program per ol
  program, computing a whole tick. Inputs are every declared relation's
  facts (boxed arguments); they are converted to native tables (sorted
  arrays of rows); each stratum's rules become loops over the tables (an
  atom whose first column is known is found by binary search), from the
  plans of `Plan.gbody`; a recursive stratum runs rounds until no table
  grows; aggregates sort (key row, value) pairs and cut runs; the result is
  the output and next-state relations' rows.
- **Dispatch** (`GirGen.gen_run`, `ir_exec`): `ir_exec` is defined as the GIR
  semantics (`ir_exec_ref`). Extraction realizes it by
  `runtime/girhook/gir_hook.ml`: the compiled module printed from a program
  structurally equal to the one asked for, if one is linked and `OL_GEN` is
  `1` or `check`; else the semantics.
- **Printer** (`runtime/gen/girprint.ml`) and **runtime**
  (`runtime/gen/rt.ml`): GIR to OCaml text; `olgen FILE.ol OUT.ml` prints a
  program's module (dune rules in `runtime/bench/dune` and
  `runtime/test/dune` print the suite's and the tests' modules).
- **Carried state (M4)** (`GirGen.genc`, `genc_tick`, `genc_load`,
  `genc_dump`): three GIR programs per ol program. The state lives between
  ticks as the generated code's own tables (one sorted native array per state
  relation). The step program takes the input facts and the carried tables;
  a state relation's table for the tick is the carried one merged with that
  relation's input rows (the carried one itself when there are none). It
  returns the outputs, each state relation's added and removed rows (next
  table minus carried one and back, natively, then decoded), and the next
  tables, so a tick neither encodes the whole state nor decodes the whole
  next state. **Delta next state**: when a state relation's next rules
  include a copy rule (`Rules.copy_of`, of the relation's arity), the next
  table is the tick's table itself, merged with the other rules' rows only
  when there are some; nothing is removed, and the added rows are computed
  only when something can have been added.
- **Carried tables updated in place (M5)** (`GirGen.genh`, `genh_checked`):
  as `genc`, but the next table of a state relation with a copy rule is its
  carried table with the rows it gains inserted (`PInsRows`): the rows of the
  tick's input facts and of its other next rules that the carried table does
  not have, found by binary search over whole rows (`rbsearch`, `mem_row`,
  typed `PRowCmp`). Tables are growable vectors in the runtime; `Rt.vec_insert`
  merges the new rows in from the back, so rows after the last key (new ids,
  usually) cost no moves. The next state costs the rows gained, not the
  table. `genh_checked` runs only steps that pass two checks of its own
  output: no constant holds a carried table (`refree_prog`), and each table
  result is `PInsRows` on its own slot's carried table or a new table
  (`frame_ok`).
- **Heap semantics** (M5, `Gir.v`): a carried table is a value `GRef loc
  rows`, table `loc` holding `rows`. Every primitive reads it like a `GA`, and
  `PInsRows` on it gives the same location with the rows inserted. The
  location is the table's identity, so where a carried table flows (and could
  be seen changing) is visible in the values: the frame is a statement about
  where `GRef`s go.
- **In the server** (`GirServer.v`, `Server.Cur`): the server's carried
  state is a `gst`: Carried's `cst` plus the generated code (`genh_checked`,
  in place, else `genc`) and its carried tables. `gst_tick` runs a tick
  through the generated code when it has tables that stand for the state and
  does not bail, and otherwise through `cst_tick`; the new `cst` is built
  from the tick's delta (`cst_after`: views, keys known to hold, the state by
  `apply_delta`). In place, a state hands its tables to at most one tick
  (`Cur`'s `owns`); a state that ticks again (its tick was rolled back, or a
  failed group commit put it back) reloads them from its facts. With OL_GEN
  set and a module printed from the program linked (`ol gen code FILE
  OUT.cmxs`, `ol run FILE --gen OUT.cmxs`), serial ticks run this way;
  OL_GEN=check compares each with `ist_tick`.
- **Skipping strata** (M6, `GirSkip.v`, `genm`): the step also carries,
  from the tick before, every stratum head's table and one flag per
  declared relation (whether its facts may differ from the last tick's,
  apart from this tick's inputs), and whether those are from a tick at all
  (not after a load). A stratum runs only when a relation it reads, or one
  of its heads, may have changed (`any_flag`); otherwise its heads keep the
  carried tables. A head's flag after its stratum is whether its table
  differs from the carried one (`PTabEq`, a new primitive: equal rows), so a
  stratum that ran and came out the same changes nothing downstream. A
  state relation's next table is computed only when a relation its next
  rules read may have changed; otherwise it is the carried state table and
  nothing is added or removed. The flags a tick leaves: the relation had
  input facts, or (a state relation) gained or lost facts. In the server it
  is `KM` (`OL_GEN_KIND`, default order h m c).
- **Next state from candidates** (`GirSkip.cgk_one`, used by `genm`'s
  `skip_next`): a state relation with a keep rule whose other literals are
  all negated (`Incr.mode_of = KAnti cs`), whose keep rules all have its
  arity and do not read it outside their first literal (`anti_ok`), gets
  its next table as `Incr.rel_delta` finds it, not from all its rows. `G`:
  the other next rules' rows; `C`: the rows of the candidate rules `cs`;
  `K`: the keep rules (the program's own rules) run with `C` as the
  relation's table; removed `R = (C \ K) \ G`; added `A = G \ T`. The
  next table is the relation's table itself when `R` and `A` are empty,
  else `(T \ R) ∪ G`; with no input facts of the relation this tick, the
  deltas are `A` and `R` directly. Other relations keep `cgc_next`'s code.
- **Wide intermediate arithmetic** (`PArith`): integer arithmetic nested in
  integer arithmetic is compiled to one primitive whose meaning is the
  evaluator's own `ceval` of the arithmetic (a template over the leaves'
  values), with only the result required to fit 63 bits. Hashes such as
  `std/text.ol`'s `mix` (`(a * K1 + b * K2 + c) % M`) no longer bail.
  `cg_expr_ok` holds as before (proved through `cg_expr_ok2`: every fused
  template stands for its expression, `tmpl_rep`).
- **Coverage**: `gen` is generic and covers every program in the repository
  (all 19 under `bench/` and `examples/`, the suite included).

## What is proved

- `GirGen.cg_expr_ok`: compiled expressions compute `Plan.ceval` (a native
  result decodes to the evaluator's value).
- `GirFacts`: decoding is injective (`dec_inj`), typed conversions agree with
  decoding (`enc_ty_dec`, `dec_ty_dec`, `row_enc_decs`, `row_dec_decs`), the
  sort model is a strictly sorted, duplicate-free list of the same elements
  (`sort_dedup_ok`, `sort_rows_ok`).
- `GirProof` (M1), building up to the program theorem:
  - plans: `cg_cols_ok`, `bsearch_ok`, `cand_ok`, `cg_plan_ok` (a compiled
    plan computes `Plan.gexec` over the table source, binary search included);
    binary search is the primitive `PBsearch` (`Gir.gbs`), and `gbs_spec`
    (where the predicate holds on a prefix, the search returns its length)
    with `gbs_rows` (the same on the rows' values) gives `bsearch_ok`;
  - rules: `cg_rule_ok` (plain rules and aggregates: sorted pairs, groups);
  - head tables: `cg_merge_ok`, `cg_head_ok`, `cg_heads_ok` (each rule's rows
    sorted, then merged: strictly sorted and exactly the derived facts);
  - recursive strata: `sn_fold_spec`, `contrib_spec`, `round_ok`,
    `round_match`, `round_step`, `loop_ok`, `cg_rec_ok` (the generated
    semi-naive loop runs `Rules.sat_split`'s rounds: same tables, same deltas,
    same stopping round; it may bail one round earlier, never later);
  - strata, inputs and results: `cg_strata_ok`, `split_rels_spec`,
    `facts_of_spec`, `cg_next_ok`, `dec_table_ok`, `main_ok`;
  - **`gen_run_spec`**: `gen fuel p = Some g -> StronglySorted flt state ->
    gen_run g state inputs = Some (s', outs) -> tick fuel p state inputs =
    Some (s', outs)`. With `ir_exec` realized by the hook, this covers the
    compiled code exactly as far as the trusted base below is right.
  - `GirCarried` (M4): `crep p tabs s` (each state relation's table's rows
    are exactly its facts in `s`); `enc_c_ok`, `encs_c_ok` (carried tables
    merged with the inputs stand for `add_facts inputs s`); `copy_n_out`
    (a copy rule's output is its relation's facts); `cgc_next_ok` (next
    tables and decoded deltas, both the copy and the general case);
    `strata_keep_states` (strata never change state relations: their heads
    are derived or output);
  - **`genc_tick_spec`**: `genc fuel p = Some g -> crep p tabs s ->
    genc_tick g tabs inputs = Some (tabs', a, dl, outs) -> exists s', tick
    fuel p s inputs = Some (s', outs) /\ crep p tabs' s' /\ a = fresh s' s /\
    dl = fresh s s'`; **`genc_load_spec`** (a sorted state of state
    relations loads to tables that stand for it) and **`genc_dump_spec`**
    (tables that stand for a state dump to it).
  - `GirInPlace` (M5): `rbsearch_ok`, `mem_row_ok` (binary search over whole
    rows, `PRBsearch`, through `gbs_rows`, finds exactly the members of a
    strictly sorted table), `not_in_ok`,
    `cgh_next_ok`; **`genh_tick_spec`**, `genh_load_spec`, `genh_dump_spec`
    (as for `genc`).
  - `GirFrame` (M5): `geval_erase` (evaluation commutes with forgetting
    locations, `erase`: each `GRef _ l` a `GA l`; through `prim_sem_erase`
    and the sort, merge and decode lemmas), `run_prog_erase`; `frame_spec`
    (in a run on carried tables of a program passing `frame_ok`, table result
    `j` is a new table or carried table `j` itself);
    **`genh_inplace_spec`**: `genh_checked fuel p = Some g -> crep p (map GA
    rows) s -> genc_tick g (tagged rows) inputs = Some (tabs', a, dl, outs)
    -> exists s', tick fuel p s inputs = Some (s', outs) /\ crep p (map erase
    tabs') s' /\ a = fresh s' s /\ dl = fresh s s' /\ forall j t, nth_error
    tabs' j = Some t -> (exists l, t = GA l) \/ (exists l, t = GRef j l)`.
    The outputs and deltas are ol facts (no table in them); each next table
    is a new one or the slot's own carried table. So inserting rows into
    carried table `j` in place changes no other result of the tick: the
    frame.
  - `GirSkip` (M6): `skip_stratum_ok` (one stratum: computed or carried,
    its heads' tables stand for `saturate`'s result either way; when the
    carried tables are a tick's, the clear flags name relations with the same
    facts as that tick had at the same point: `saturate_ref_frame` on the
    stratum's relations, `run_strata_frozen` for the later strata),
    `skip_strata_ok`, `skip_next_ok` (a next table computed, or carried when
    nothing its rules read changed, with the tick before's next state being
    the state); `cgk_one_ok` (the candidate code gives `cgc_next`'s
    `next_entry`: the rows are exactly the next rules' facts on the tick's
    database, the deltas against the carried table exact; from
    `IncrProof`'s `keep_rule_iff`, `cand_sound` and `cand_complete`, through
    `cand_cover` and the set lemma `kanti_sets`; the keep rules are run over
    `repl`, the database with the candidates as the relation's facts, which
    `keep_sem_frame` shows they cannot tell apart); **`genm_tick_spec`** (as `genc_tick_spec`, for `crepm`: the
    state tables stand for the state, and when the carried tables are from a
    tick, there is that tick's database whose strata reach a database the
    head tables stand for, which has the state's facts of every relation
    whose flag is clear, and whose next state is the state) and
    `genm_load_spec`.
  - `GirServer` (server): `cst_after_spec` (a tick's new `cst` from its
    delta: the state, `step_ok`, the keys); **`gst_tick_spec`**: from a
    `gst_ok` state, for either value of `own`, `gst_tick` returns `tick`'s
    next state and outputs, a step with `step_ok` (so `share_step_correct`,
    `key_step_correct`, `answers_rows_correct` apply to it as to
    `cst_tick`'s), and a `gst_ok` new state, or `None` exactly when `tick`
    does; `gst_new_spec`, `gst_set_spec`, `gst_built_ok`, `gstep_built_ok`
    (every state and step the server builds); **`gst_tick_frame`**: in
    place, the tables a tick runs on are each its slot's carried table, and
    each next table is a new table or its own slot's.
  - Proof method: the generated code is matched with `Plan.gexec` and
    `Rules.sat_split` as sets, and strict sortedness turns equal sets into
    equal lists (`fsorted_unique`, `rlt_unique`), so the theorem is an
    equation on the tick's actual results, not up to permutation.

## Trusted base (new), every line

The generated code runs only with `OL_GEN` set. What it trusts beyond the
existing extraction:

1. **The printer** `runtime/gen/girprint.ml`: each GIR construct prints to the
   OCaml construct with the meaning `Gir.geval` gives it; each primitive to
   an OCaml expression computing `Gir.prim_sem` (or raising `Rt.Bail` where
   that is `None`). Particular points:
   - locals are renamed to fresh names (no capture);
   - every primitive's arguments are bound with `let` before the operator
     runs, so a bail in any argument bails (GIR is strict; `&&` and `||` in
     OCaml are not);
   - `XRange` prints as a downward loop that never computes `lo - 1` or
     `hi - 1` when it would overflow;
   - integer constants out of OCaml's range are refused;
   - comparisons: typed comparators per column type (`Int.compare`,
     `String.compare`, `Bool.compare`, lexicographic tuples, `Rt.list_cmp`,
     `Rt.either_cmp`) and `compare` for `PCmp`, all computing `value_cmp` on
     the values the natives stand for; `=` for `OEq` and `PRowEq`, computing
     `value_eqb` (native forms are injective, so structural equality is the
     same).
   - `x / 2` prints as `x asr 1` (exactly `Z.div x 2` on every OCaml int);
   - a chain of `OConcat`s prints as one `String.concat ""` over its operands,
     all bound first, left to right (string concatenation is associative, and
     each operand is evaluated, and can bail, exactly as in the chain);
   - `OEscape` prints as `Rt.escape`;
   - `PTabEq ts` prints as `Rt.vec_equal` with the row type's comparator;
   - `PArith t` prints as `t` with the native operations over its
     arguments (as `PBin` prints them), and when one of them bails,
     `Rt.arith_z t args`: the extracted `ceval` itself on the boxed
     arguments, its result converted back or a bail;
   - a carried-state program carries as many values as its load returns
     (`Girprint.carried_count`: for `genm`, flags and head tables besides the
     state tables); a dump reads the first ones (it matches a prefix: `genm`'s
     dump is `genc`'s, registered under the same program);
   - `PBsearch n upper` prints as `Rt.bsearch` with `below` the row's first
     column `compare`d with the key (`< 0`, or `<= 0` for the upper bound;
     `fun _ -> true` for rows with no columns), `PRBsearch ts` with the
     row's typed comparator `< 0`: `Gir.first_below` and `Gir.row_below` on
     the values the natives stand for;
   - the main tuple's components are bound in order, the table results last,
     so nothing reads a carried table after `PInsRows` has changed it;
   - a value `GRef l rows` is carried table `l`'s physical vector, a `GA` a
     vector no carried table is (the printed code does not tell them apart:
     both are vectors, and every operation that hands back the same vector
     keeps the `GRef` in the model).
   - `olgen --rt` pastes rt.ml into the module (dune's dev profile otherwise
     hides Rt from the inliner): the same source.
2. **The runtime** `runtime/gen/rt.ml` (about 130 lines): checked integer
   arithmetic (`add`, `sub`, `mul`, `neg`, floor `div` and `md` with Z's
   conventions at 0), `string_of_int` as `show_int` on 63-bit integers,
   `sort_dedup` (`List.sort_uniq` after a sortedness check) as
   `Gir.sort_dedup` on lists where the comparator is a strict total order
   (the generated comparators are, on well-typed rows), the string built-ins
   through the core's own realizations with `Z` conversions, boxed/native
   conversions; tables as vectors (`vec_of_list`, `vlen`, `vget`,
   `vto_list`); `vec_insert` as `PInsRows`: it checks the precondition
   (rows strictly sorted, none in the table, by binary search, which is
   `gmem` on a strictly sorted table) before changing anything, then merges
   from the back into the vector, growing its capacity by doubling;
   `escape` as the core's `escape` (two passes: the result's length, then
   the bytes; checked against `Oc_core.escape` on 200000 random strings in
   gen_agrees); `bsearch` as `Gir.gbs` from 0 to the length with 64 halvings
   (an integer loop; the search itself and its correctness, `gbs_spec`, are
   in Rocq: the binary searches that were GIR loops are now this one
   primitive, so the printer prints no search of its own); `vec_equal` as
   `Gir.tabs_eqb` (same length, every row comparing equal; a vector is
   equal to itself, `row_cmp` being reflexive); `arith_z` as `PArith` past
   the native range (the extracted `Oc_core.ceval`, and `ofz`); `traced` only prints where
   a printed program bailed (OL_GEN_TRACE), and changes no result.
3. **The registry** `runtime/girhook/gir_hook.ml`: a linked module's
   function is used only for the entry point (`Exec`, `Step`, `Load`,
   `Dump`) and the program it was printed for (structural equality on the
   GIR program, embedded in the module by `Marshal`). The entry point is
   part of the key: a program with no state relations has a step program
   equal to its tick program, and keyed by program alone the step function
   (another calling convention) was found for the tick (caught by
   gen_agrees on csi.ol, fixed).
4. **Carried tables across extraction** (`extraction/Extract.v`,
   `ir_step`/`ir_load`/`ir_dump`, and `Gir_hook.step`/`load`/`dump`): the
   tables a compiled load or step returns are that module's own OCaml
   arrays, not extracted `gv` values. Each is wrapped as `(mark, array)`, a
   two-field block whose first field is a unique mark (no `gv` constructor
   has two fields), and every call checks where its tables came from:
   wrapped tables go only to the compiled step and dump, `gv` tables only
   to the GIR semantics, a mixed list gives `None`, and a compiled step
   given an unwrapped table bails. (An earlier version assumed the
   tables' origin instead; gen_agrees under `OL_GEN=check`, which hands the
   GIR semantics' tables to `genc_tick`, segfaulted on it.)

5. **Ownership in the server** (`Server.Cur`, about 10 lines): a
   `Cur.t`'s `owns` is true only while no in-place tick has been given its
   tables (it is cleared before `gst_tick` runs with `own = true`, and only
   a tick's new state starts with it set). With `gst_tick_frame`, the
   tables a state owns are physically its model's tables: only an in-place
   step changes a table, only the slot's own, and the old state never uses
   it again. A state that no longer owns its tables reloads them
   (`gst_tick_spec` holds for `own = false`), so rollbacks and put-back
   states cost a reload and change nothing.
6. **`retag`** (`extraction/Extract.v`): `GirServer.retag` makes each table
   its slot's `GRef` in the model; on a printed module's tables (wrapped
   vectors) it is the identity, which is right because `GA` and `GRef`
   tables are the same vector there (item 1).
7. **`ol gen code` / `--gen`** (`runtime/bin/gencode.ml`): the plugin is the
   printer's output for the program at the server's fuel, compiled by the
   build tree's OCaml (Dynlink checks its interfaces against the running
   ol). Gir_hook uses a function only for the program it was printed from,
   so a stale or foreign plugin is unused, not misused.

Checks of the trusted base:
- `runtime/test/gen_agrees.ml` (in `dune test`): for 8 programs
  (`runtime/test/gen_ops.ol`, which calls every `Rt` primitive and every
  shape the generator emits, and suite/example programs), 300 random states
  and inputs each, with integers at and past the 63-bit edge and unusual
  strings: the printed module's result is exactly `ir_exec_ref`'s (the
  extracted GIR semantics), including where both bail, and every generated
  tick that does not bail equals `tick`. For carried state, the compiled
  load, step and dump agree with the GIR semantics' (rows and dumps), and
  every `genc_tick` that does not bail gives `tick`'s outputs and next state
  and exactly `fresh s' s` and `fresh s s'`. Clean on 1000 to 4000 rounds
  per program on OCaml 5.3 and on the default rounds on 4.14.
- `OL_GEN=check` in `bench/suite.exe` compares every timed tick with
  `ist_tick`.
- `runtime/test/gen_server.ml` (in `dune test`, under OL_GEN=check):
  random events through the serial server path with and without generated
  code (the todo list with a failing key check, rooms, timers) give the
  same outcome and state after every tick, with ticks rolled back, states
  put back to the carried state of three ticks before (a failed group
  commit; their tables had since been updated in place), states set and
  programs reloaded in between; and the server compares each generated tick
  with `ist_tick`. Ignoring ownership (always `own = true`) makes it fail.

## Follow-ups

- Benches that build request inputs by hand need the platform's `tick(rid)`
  beside each request since `Elab.tie_ticks` (d503026): without it no rule
  that reads a request through a view fires, and the bench times an empty
  tick. `suite.exe` adds it and refuses a response that differs from
  bench/rust's (size and fnv); `ceiling`, `cgproto`, `olbench`, `olprof`,
  `postprof`, `reachprof` and `reportprof` add it too (0f68905).
- The parallel batch path (`--workers N`, N > 1) still runs full ticks
  (`step_d`); generated code runs on the serial path.

## Measurements (benchq headless, 2 cores, medians of 3 alternating runs, µs)

| benchmark | ist_tick | gen (M1) | genc (M4) | genh (M5) | Rust |
|---|---|---|---|---|---|
| todo-get-10 | 5.15 | 3.25 | 2.50 | 2.54 | 0.41 |
| todo-get-100 | 46.6 | 33.3 | 27.2 | 26.1 | 3.35 |
| todo-get-1000 | 584 | 391 | 273 | 264 | 32.6 |
| todo-post-1000 | 19.5 | 118 | 13.8 | 0.61 | — |
| reach-200 | 221 | 129 | 62.0 | 61.1 | 5.5 |
| report-300x1500 | 580 | 355 | 207 | 208 | 21.4 |

(gen column from before the runtime was pasted in; genc and genh with it.)

Then two-pass escape and concatenation chains (b4a0077, "before" below) and
binary search as the primitive (5b0ca95, "after"); same harness, the two
builds alternated in one benchq sequence, medians of 3 (other projects'
benchmarks were running on other cores):

| benchmark | ist | genc before | genc after | genh before | genh after |
|---|---|---|---|---|---|
| todo-get-10 | 5.3 | 1.99 | 1.94 | 2.06 | 2.06 |
| todo-get-100 | 48 | 21.8 | 20.6 | 21.7 | 21.2 |
| todo-get-1000 | 640 | 224 | 210 | 216 | 219 |
| todo-post-1000 | 21 | 14.5 | 14.4 | 0.54 | 0.51 |
| reach-200 | 231 | 65.8 | 53.3 | 63.6 | 52.6 |
| report-300x1500 | 640 | 222 | 193 | 228 | 194 |
Responses checked against bench/rust's (size, fnv) by `suite.exe`. genh's
todo-post posts a new item per tick (the tables change in place, so the
identical tick cannot be replayed): the state grows from 1000 rows, each tick
appends one in O(1). Remaining: reach's semi-naive rounds over sorted lists
(a visited set would make each round its delta), report's grouping by sort
and GC, todo-get's string building.

### Through the server (bench/par.sh, bench/app.ol, SQLite, 16 clients, 4 s)

benchq headless 8 cores (server on 4, load generator on 4), medians of 3
alternating runs, requests/s (p50 latency). `default w1`: today's serial
path (incremental `ist_tick`); `default w4`: parallel batches on 4 workers
(full ticks); `gen`: OL_GEN=1 with `ol gen code`'s plugin (serial, in place).
Every reply was 200 or 303.

| todos | POST | default w1 | default w4 | gen |
|---|---|---|---|---|
| 1000 | 0% | 1119 (13.9 ms) | 2101 (7.2 ms) | 3769 (4.0 ms) |
| 1000 | 10% | 914 (17.0 ms) | 1192 (12.9 ms) | 2223 (7.1 ms) |
| 100 | 0% | 8295 (1.7 ms) | 10279 (1.2 ms) | 13638 (0.8 ms) |
| 100 | 10% | 1777 (8.7 ms) | 2116 (7.1 ms) | 3063 (5.2 ms) |

### Friendzi (fzprof, 50 lobbies x 8 players, 2 rounds; benchq headless 2 cores, medians of 3)

Median tick ms per event, incremental (`FZ_INCR=1`) against generated code
(`FZ_GEN`, OL_GEN=1; `FZ_INCR=check` with it: all 438 ticks of a 20x6 run
equal `tick`):

| event | incremental | generated |
|---|---|---|
| report | 0.161 | 1.287 |
| open | 0.453 | 1.541 |
| join | 0.129 | 0.312 |
| add_game | 0.162 | 0.598 |
| clock | 0.559 | 25.18 |
| host | 0.075 | 0.337 (falls back) |
| start | 0.351 | 170.5 (falls back) |

Generated code loses here: it computes every stratum over the whole state on
every tick, where the incremental tick runs only the strata whose inputs
changed (M6: dirty-stratum skipping). `host` and `start` bail (their
arithmetic leaves 63 bits: `mix`, the deal seed) and fall back to `cst_tick`
from a state with no incremental carry (`cst_after` starts it again), which
rebuilds it: 170 ms. Both are M6 items.

### M6: skipping strata (ea15424)

Friendzi (fzprof, 50 lobbies x 8 players, 2 rounds; benchq headless 2
cores, medians of 3 alternating runs; tick ms per event): incremental
(`FZ_INCR=1`), generated in place (`h`, `genh_checked`), generated skipping
strata (`m`, `genm`). The earlier Friendzi table above was taken with a
per-fact `states_of` in `GirServer.loadable` (fixed here: it made every
reload of the tables cost seconds), so its generated columns are not
comparable.

| event | incremental | h | m |
|---|---|---|---|
| report | 0.172 | 0.695 | 0.316 |
| open | 0.472 | 0.300 | 0.325 |
| join | 0.136 | 0.337 | 0.206 |
| add_game | 0.169 | 0.603 | 0.323 |
| clock | 0.540 | 1.348 | 1.116 |
| host | 0.077 | 0.324 (falls back) | 0.359 (falls back) |
| start | 0.368 | 1.236 (falls back) | 1.373 (falls back) |
| all 1378 ticks | 365 ms | 641 ms | 458 ms |

`host` and `start` bail in both kinds (their hashing leaves 63 bits) and
fall back to `cst_tick` from a state with no incremental carry, about 130 ms
of `m`'s 458; without them `m` is about the incremental tick's total. Every
generated tick of a 20x6 run under `FZ_INCR=check` equals `tick`.

bench/app.ol through the server (par.sh, todos 1000, workers 1, SQLite;
medians of 3): default 1073 / 872 req/s (0% / 10% POST), `h` 3589 / 2123,
`m` 3133 / 1915. `m` pays for its flags and carried head tables, and its
copy relations are merged rather than updated in place.


### Fused arithmetic: no more fallbacks on Friendzi (c89ecdb)

Same fzprof setup (benchq headless 2 cores, medians of 3 alternating runs,
tick ms). Every one of the 1378 ticks now runs through generated code.

| event | incremental | h | m |
|---|---|---|---|
| report | 0.164 | 0.716 | 0.323 |
| open | 0.480 | 0.290 | 0.302 |
| join | 0.132 | 0.338 | 0.200 |
| add_game | 0.158 | 0.608 | 0.311 |
| clock | 0.558 | 1.085 | 0.478 |
| host | 0.078 | 0.089 | 0.082 |
| start | 0.347 | 0.739 | 0.421 |
| all 1378 ticks | 363 ms | 606 ms | 379 ms |

## Next: incremental generated code (design, before the proof)

Where `genm`'s ticks go on Friendzi (perf over 8 rounds, e308f55):
- About a third is GC.
- The hottest generated loops are next-state blocks that scan a whole state
  relation. Those are keep rules, for example `next seat(l, m, p, t) :- seat(l, m, p, t),
  not dealing(l), not reset_round(l), not out(l, p).`
- These blocks run whenever anything they read changed, and each run costs
  the relation's size.

The incremental interpreter (`FZ_INCR=1`; `OL_IVM` is off by default) does
not scan here. `Incr.rel_delta` finds the facts that may stop being kept
from the negated relations' facts (`KAnti`, `cand_rules`: a join from `out`,
`closing`, and so on into the relation, by its first column), and keeps the
rest. That, not IVM inside strata, is most of its lead.

### Step one: next state from candidates

This takes the delta from this tick for the next state, and the proof reuses
`IncrProof`'s keep-rule lemmas.

It applies to a state relation `h` whose keep rules have only negated
literals (`mode_of = KAnti cs`). The next table is `(h \ (L \ G)) ∪ G`,
where:
- `G` is the rows of the other next rules.
- `C` is the rows that `cs` derive. They are compiled as rules by the
  existing `cg_merge`, so `cg_merge_ok` covers them.
- `L` is the candidates no keep rule holds for: `C` minus the rows of the
  rules `h(xs) :- C(xs), <negated literals>`, evaluated over a table of `C`.

The added rows are `G \ h` and the removed rows are `L \ G`. The cost is the
negated relations' facts and the candidates, not the size of `h`.

The theorem is stated as `next_entry`: the rows are exactly the next rules'
facts on the tick's database. It follows from `keep_rule_iff`, `cand_sound`
and `cand_complete`.

### Step two: deltas inside strata

This follows `Ivm.v` (delete-and-rederive), and is needed only if step one
does not close the gap; on Friendzi the strata are already skipped the way
the interpreter skips them.

Each non-recursive stratum whose rules qualify (`ivm_ok`):
- evaluates each rule once per positive or negated atom, with that atom
  reading only its relation's change;
- reads, for the other atoms, the new table and the removed rows;
- then rechecks the candidates with the head bound.

The change of each relation comes from carried values:
- for state relations, the last tick's added and removed rows;
- for inputs, the last tick's input tables;
- for heads of earlier strata, the rows a re-run changed.

The theorem follows from `Ivm.ivm_spec` (`evd_superset`, `recheck_iff`).

### Then

In-place updates for `genm`, and the per-tick costs:
- the full-state `apply_delta` list built every tick in `cst_after`;
- the passes over all 156 relations.

Profile by object (perf, 8 rounds of Friendzi through `genm`): the printed
module is 24% of the time, the rest is the runtime: GC (about 35%), and the
carried state's bookkeeping after a generated tick, mostly `rows_of` scans
of the whole state list (`Carried.ist_rows` on a state with no incremental
carry, called by `tick_kok` for each key of a relation the tick added to,
and by the server's key and answer checks) and `apply_delta`'s merge of the
whole state list. So before step one, the cheaper lead may be giving the
generated path's `cst` a per-relation index of the new state (from the
delta), so `cst_rows` stops scanning.

### A per-relation index for the generated path

After a generated tick the state now carries an index of each relation's
facts (`IncrState.CIx`, an `rmap`), instead of no incremental carry at all.

- `Carried.ix_next` builds the index from the tick's delta. Only the
  relations the tick changed are touched, each through `apply_delta`.
- The index is first built from the state's list (`ix_build`) only when the
  state before carried something else.
- `ist_rows` reads the index, so `cst_rows` and `tick_kok` no longer scan
  the state.
- The agreement is part of `carry_ok`: each entry is strictly sorted and
  holds exactly that relation's facts. It is kept by `ix_upd_ag` and
  `ix_build_ag`, and gives `ist_rows_spec`.
- `GirServer.ist_after` is the new `ist`. `ist_after_spec` and
  `cst_after_spec` use it.
- On the default path, an indexed state starts its next incremental tick as
  a state with nothing carried does (`ist_start`).

Measured with fzprof on Friendzi, 50x8: the `rows_of` scans are gone from
the profile, but the time per tick did not change (`m` 394 ms over the 1378
ticks, the incremental interpreter 362 ms, medians of 3). What remains
outside the printed module is mostly GC: major marking and sweeping, about
a third of the time. The likely source is the arrays and lists that the
next-state blocks and recomputed strata build on every tick, which step one
also targets. `apply_delta` shares the state list's tail after its last
change.
