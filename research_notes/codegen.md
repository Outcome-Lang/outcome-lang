# A proved code generator: GIR

Status (2026-10-26): work in progress, opt-in only (`OL_GEN`). Nothing on a
default path uses it.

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
  program's module (`bench/gen.sh` for the suite).

## What is proved

- `GirGen.cg_expr_ok`: compiled expressions compute `Plan.ceval` (a native
  result decodes to the evaluator's value).
- `GirFacts`: decoding is injective (`dec_inj`), typed conversions agree with
  decoding (`enc_ty_dec`, `dec_ty_dec`, `row_enc_decs`, `row_dec_decs`), the
  sort model is a strictly sorted, duplicate-free list of the same elements
  (`sort_dedup_ok`, `sort_rows_ok`).
- To do (M1): plans, rules, strata, the program; `gen_run_spec`
  (generated program returns ⇒ it returns `tick`'s next state and outputs).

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
3. **The registry** `runtime/girhook/gir_hook.ml`: a linked module is used
   only for the program it was printed from (structural equality on the
   GIR program, the program embedded in the module by `Marshal`).

Checks: `OL_GEN=check` in `bench/suite.exe` compares every timed tick with
`ist_tick`. To do: a differential test of every `Rt` function against the
extracted `prim_sem`, and of printed programs against `ir_exec_ref`.
