# A proved code generator: GIR

Status (2026-10-26): M1 and M4 proved. `GirProof.gen_run_spec` (a tick
through the generated program) and `GirCarried.genc_tick_spec`,
`genc_load_spec`, `genc_dump_spec` (ticks on state carried as the generated
code's own tables) have no admits, and `Print Assumptions` of each is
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
2. **The runtime** `runtime/gen/rt.ml` (about 80 lines): checked integer
   arithmetic (`add`, `sub`, `mul`, `neg`, floor `div` and `md` with Z's
   conventions at 0), `string_of_int` as `show_int` on 63-bit integers,
   `sort_dedup` (`List.sort_uniq` after a sortedness check) as
   `Gir.sort_dedup` on lists where the comparator is a strict total order
   (the generated comparators are, on well-typed rows), the string built-ins
   through the core's own realizations with `Z` conversions, boxed/native
   conversions.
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

## Follow-ups

- Benches that build request inputs by hand need the platform's `tick(rid)`
  beside each request since `Elab.tie_ticks` (d503026): without it no rule
  that reads a request through a view fires, and the bench times an empty
  tick. `suite.exe` adds it and now refuses a response that differs from
  bench/rust's (size and fnv); `cgproto` and the `*prof` tools in
  `runtime/bench` have not been fixed or checked yet.

## Measurements (benchq headless, 2 cores, medians of 3 alternating runs, µs)

| benchmark | ist_tick | gen (M1) | genc (M4) | Rust |
|---|---|---|---|---|
| todo-get-10 | 5.28 | 3.25 | 2.61 | 0.41 |
| todo-get-100 | 47.9 | 33.3 | 26.1 | 3.35 |
| todo-get-1000 | 629 | 391 | 277 | 32.6 |
| todo-post-1000 | 20.3 | 118 | 13.2 | — |
| reach-200 | 218 | 129 | 111 | 5.5 |
| report-300x1500 | 574 | 355 | 258 | 21.4 |

Responses checked against bench/rust's (size, fnv) by `suite.exe`. The
remaining cost of todo-post is the O(n) merge of a new row into the
1000-row array and the native difference that finds it; making that O(delta)
needs in-place mutation (M5). Beating `ist_tick` by more on renders needs
incremental derived relations (M6).
