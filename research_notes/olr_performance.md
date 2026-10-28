# olr's speed against Chromium: where it stands, and how to go further

Status (2026-10-27). olr (`runtime/olr/`) draws ol-desktop apps natively
(`ol-desktop APP.olapp --native`). This note records how fast it is against
the WebView2 path (Chromium) on terminol, what was done to get there, where
the time goes now, and, in detail, what could close the rest of the gap.

Worktrees used for this work (`renderer-ivm` is now published on origin):

- `renderer-levels` (worktree `messin/outcome-lang-renderer`): olr itself,
  its host (`runtime/desktop/`), the generator of its level relations
  (`runtime/olr/gen_levels.py`).
- `renderer-ivm` (worktree `messin/outcome-lang-rivm`): `main` with the IVM
  evaluator work, `renderer-levels` merged in, and the unverified fast
  evaluator `runtime/fast/fast.ml` (`OL_FAST=1`). This note lives here.

## Native code-generation checkpoint (2026-10-27)

The separate [native-generation experiment](https://github.com/the-rooster/outcome-lang/blob/codex/renderer-nativegen/research_notes/native_renderer_experiment.md)
now builds and passes output comparisons on all 655 recorded ticks. It is
published on `codex/renderer-nativegen` at `68bca40`, based on `renderer-gen`
with the current renderer sources copied across. It is not enabled here or
in the Terminol preview. Its printer/runtime remain trusted; it does not
replace the verified evaluator improvements below.

Generated source shrank from about 330 MiB to roughly 9 MiB through sharing
and factoring. The latest changes cache indexes by table identity and reuse
unchanged pure rule results. Shared paint parsing and an O3 build improve
the next checkpoint. Five alternating replay rounds after warmup give
fresh-trace totals of 4737.7 -> 2791.9 ms, mixed inputs 987.7 -> 344.8 ms,
hover 1269.9 -> 953.3 ms, and text changes 981.5 -> 405.5 ms. Absolute times
vary across sessions; compare within each run. Shipped IVM uses OCaml 4.14
Flambda/O3 and native uses 5.3 Flambda/O3. A matched native comparison finds
O3 reduces totals by 9.8-18.5% versus default optimization. The paint-source
change alone regresses the native text trace 2.6% and is mostly neutral on
IVM, so it has not been ported here. These numbers describe the shared-paint
O3 checkpoint `d9618a8`.

The subsequent `68bca40` index matcher also handles literal guards and later
bound columns. Against that O3 checkpoint, a ten-round focused replay puts
the first History tick at 112.45 -> 103.2 ms; a separate profile puts selector
candidate matching at about 7.0 -> 1.1 ms. Whole-workload changes are small
and mixed across sessions, and steady hover is unchanged. All 655 outputs,
four desktop screenshots, generated-code/index checks and the full Linux
suite pass. The experiment note records both the initial mixed-input
slowdown and the follow-up where it did not recur.

Cold-render gains mask a steady-hover regression: after the first 20 ticks,
the hover trace's median of per-tick medians is 5.8 ms here versus 6.6 ms
in the experiment. That remains an integration blocker.

The experiment now has an opt-in desktop backend using this branch's font
cache, Windows painter and display-list/animation protocol. Editor, cards,
History and Jump screenshots match pixel for pixel. All 52 steps of a live
pilot completed without missing targets. Including following wait steps
to capture delayed browser updates, History's largest render-only update
median was 640.4 ms here, 149.7 ms generated, and 14.2 ms in WebView2
156.0.4314.50; Jump was 388.9 / 34.4 / 6.3 ms. Generated History varied from
219.7 to 79.6 ms across its two openings, so this does not establish an O3
desktop improvement over the earlier pilot. This pilot starts at the
project home page, unlike the earlier editor-start pilot below. The same
offscreen boundary caveats apply: these are not presented-pixel timings or
a statistically repeated browser comparison. Chromium parity remains open.

The full Linux Dune suite and targeted Windows generator/cache/index tests
pass, as do all 71 renderer checks and the native O3 output/screenshot
comparisons. Desktop builds with and without generation enabled were also
checked at the prior checkpoint. Further work must
eliminate small-update regressions, integrate the current expression-tree/
function split with GIR proofs, preserve the other native host features,
and repeat latency, memory, startup and Chromium measurements before rollout.

## Update (2026-10-27): compiled expressions and unused sibling pairs

Two further changes retain the default verified evaluator:

- `Plan.texp` still compiles names and record projections to a tree.
  `ccompile` turns that tree into reusable functions when building a plan,
  removing repeated expression-constructor dispatch. `ccompile_correct`
  proves pointwise equality with the tree evaluator, and `cexp_correct`
  still proves equality with `Expr.eval`. Missing variables, malformed
  values, branches, binding and right folds retain their failure behavior.
  This is extracted proved code, with no new trusted runtime hook or axiom.
- The `prevsib` and `earlier` relations are now enabled only when the
  stylesheet uses `+` or `~`, respectively. Terminol's current stylesheet
  uses neither; this avoids building 34,606 preceding-sibling pairs on
  History open. Sibling selectors still work when added later, on hover,
  and after nodes are removed or reordered.

Combined comparison against the pushed card fix `efcdb6a`, including the
earlier string/field-read changes: same Windows/Flambda/O3 settings, five
alternating rounds after warmup, benchq on CPUs 0/1. All **655 ticks** have
identical output multisets before timing. These are engine replay totals;
they do not include the host's font-preloading improvement.

| Recorded workload | Ticks | Before total ms | After total ms | Reduction |
|---|---:|---:|---:|---:|
| Fresh editor, History and Jump capture | 332 | 4939.5 | 4248.1 | 14.0% |
| Older History, Jump and input sequence | 140 | 992.9 | 877.9 | 11.6% |
| Older History and repeated row hover | 136 | 1211.3 | 1145.2 | 5.5% |
| Older History and individual text updates | 47 | 1015.3 | 961.6 | 5.3% |

In the fresh capture, first/second History opens are 375.9/385.6 ->
273.5/275.7 ms (27-29% lower). Initialization is 630.9 -> 523.2 ms;
the two Jump transitions are 422.9/422.5 -> 350.6/377.1 ms.
These remain much slower than Chromium's large updates.

The final 52-step live pilot with the combined native build and WebView2
155.0.4283.62 confirms the remaining gap. Largest update medians after
subtracting native app-page computation: History 574.2 ms native versus
14.0 ms browser; Jump 448.1 versus 5.6 ms. Native/browser input medians:
hover 10.4/5.8 ms, wheel 4.5/12.3, key 2.5/4.6, typing 2.5/3.6.
There were no missing targets. The browser update boundary starts before
DOM patching (`olhost._result`) and ends at the next frame/task; native
ends after its paint call. Both runs are offscreen, so these are proxies,
not presented-pixel latency. This pilot is not a repeated statistical
comparison, and should not be used to claim a whole-app speedup or parity.

Validation: 61 renderer checks, 122,733 projection cases, and 91,260
expression cases that reuse each compiled function across different
environments. Windows checks and the full Linux Dune suite pass. Rocq
rebuilt dependent proofs and extraction; `ccompile_correct`,
`cexp_correct`, `plan_out_eq`, `citick_spec`, and `ist_tick_spec` are all
closed under the global context. Main/editor, History and Jump screenshots
are pixel-identical at 1280x800 with matched app state and animation phase.
History screenshots must be captured together because relative timestamps
change with wall-clock time even when animation is frozen.

A selector join-order experiment (visit relatives before matching their
compound) was removed: it helped the fresh trace but regressed some older
workloads. The sibling-combinator gate remains. Runtime plans now carry
functions; artifacts and persisted app state still contain ordinary
programs/values. A future GIR integration must consume the `texp` tree,
rather than the executable function returned by `cexp`.

## Update (2026-10-27): premeasure the fonts actually used

The desktop host still preloaded legacy font IDs 0..3, although olr now
requests `1000 + weight * 4 + italic * 2 + monospace`. It therefore laid
out new text with missing widths, measured them, then laid it out again.
The host now preloads the common 400/600 sans/mono IDs and learns other
fonts from `need_glyph`. A newly observed font receives all known glyphs;
subsequent characters are measured in all observed fonts. Metrics still
come from the same native callback, with no approximation.

Main/editor, History and Jump screenshots at 1280x800 and a fixed animation
phase are pixel-identical before/after. Cache tests cover actual font IDs,
UTF-8, CSS icon escapes, new fonts/text and repeated hits; Windows tests
and the incremental full Linux suite pass. In a fresh 52-step capture,
glyph retries dropped from three to one (initial discovery of uncommon
fonts). First History open no longer runs the extra 341 ms glyph pass.
Timing with trace capture is diagnostic, not a stable latency benchmark;
the retained earlier pilot also improved, but does not establish a general
percentage speedup. Startup still discovers uncommon weights on demand.

The fresh capture has 332 ticks, including the editor and current History
contents. Three measured engine replays after warmup take a median 4867 ms
in total; History opens take 359/344 ms and the two Jump transitions
458/403 ms. This confirms that the old traces underrepresent the current
live workload. Its largest profiled relation is `earlier` (all preceding
sibling pairs): 34,606 facts on the first History open. That is the next
target. Captures and screenshots remain local because they contain page
text; repeatable comparisons should use the same capture, not compare
these totals with the older 140-tick trace.

## Update (2026-10-27): measured optimizations in the verified evaluator

The card flex-column minimum fix is published as `efcdb6a`. The next round
keeps the verified evaluator as the default and retains two changes:

- CSS substring, character-search and `var()` helpers use the language's
  existing byte-string primitives, preserving their boundary behavior.
  This avoids allocating a list and interpreting a fold for each scan.
- `Plan.cexp` collapses record projections into `CField`: one tail walk
  followed by the selected field. Previously each nested projection
  interpreted another expression and allocated an option. `cfst_correct`,
  `csnd_correct` and the updated `cexp_correct` prove exact agreement,
  including malformed records and missing values. The extracted core is
  regenerated from these proofs; no new trusted realization or axiom.

Matched Windows builds on an i5-13600KF, OCaml 4.14 Flambda, Dune release
profile and `OCAMLPARAM=_,O3=1`; five alternating rounds after a warmup,
serialized through benchq on logical CPUs 0 and 1. Before is `efcdb6a`;
after includes both changes. These are **engine replay times**, not
input-to-screen latency or a fresh Chromium comparison.

| Recorded workload | Ticks | Before total ms | After total ms | Reduction |
|---|---:|---:|---:|---:|
| History, Jump and input sequence | 140 | 985.9 | 883.0 | 10.4% |
| History and repeated row hover | 136 | 1173.6 | 1104.7 | 5.9% |
| History and individual text updates | 47 | 952.1 | 922.0 | 3.2% |

Totals are medians of per-run totals. Per-tick medians in the first
workload: initialization 297.3 -> 261.7 ms, first History open 174.9 ->
162.1 ms, second History open 183.0 -> 153.0 ms. This is useful progress,
but the large-update gap to Chromium in the earlier measurements below
remains substantial. A separate matched release build without `O3`
also improved aggregate replay time, by 3.8-6.4%.

Validation: all outputs match on all 323 recorded ticks before timing;
all 52 renderer checks pass; 122,733 projection cases agree with the
reference interpreter on both Windows and Linux; the full Linux Dune
test suite passes. The Windows full-suite attempt encountered fork and
file-lock limitations, so it is not reported as passing. Rocq rebuilt
the dependent incremental evaluators and extraction; `Print Assumptions`
for `cexp_correct`, `plan_out_eq`, `citick_spec` and `ist_tick_spec` says
each is closed under the global context.

The new `runtime/olr/bench_replay.py` checks output equality, alternates
variants, supports separate runtime executables via `--runner`, and
records hashes, individual samples and medians in JSON. Raw traces contain
private page text and are kept outside the repository. `OLR_IVM_PROFILE=N`
in `olr_tool` provides an incremental stratum breakdown, including
allocation and GC counts, without changing the evaluator; its extra pass
is diagnostic and must not be used for benchmark timing.

A live 52-step pilot on the current Terminol build is less conclusive:
History's largest native update improved by about 3-4%, but Jump timings
and peak managed heap varied between runs. Do not extrapolate the replay
percentage to the whole application or claim a stable memory reduction.
The browser measurement now starts at `olhost._result`, before DOM
patching, through the next frame/task; the earlier MutationObserver timer
omitted patch work. WebView2 155.0.4283.62 measured 6.6/16.3 ms for its two
History updates and 1.9/6.0 ms for Jump. Native large updates remain much
slower. These offscreen timings are scheduling/rendering proxies, not
measurements of pixels presented to the monitor. The next step is a new
renderer-input capture of the current application, since the older replay
workloads underrepresent its live cost.

Experiments removed after measurement: a flattened child-frame relation,
shared text/glyph relations, per-property maximum-rank cascade grouping,
independent provisional flex frames, ASCII/trim fast paths, a separate
forced-break relation, and physical-identity value comparison. Their gains
were inconsistent or other workloads regressed. Keep those results in
mind before retrying the same approaches.

## Update (2026-10-27, later): style sharing and after

Done since the sections below were written (outputs identical on the
recorded traces; the fast evaluator agrees on every tick):

- **Style sharing (5.1)**: elements with the same matched rules, style
  attribute and dynamic layout overrides share their cascade, `var()`
  substitution and longhands, keyed by a style name (a string: keys made of
  the rule lists themselves hashed alike in the fast evaluator, which hashes
  at most 24 nodes of a value, and cost more than they saved). `var()` is
  looked up from the nearest element declaring any custom property.
  Dynamic paint overrides (`:hover` colours) stay out of the style and go on
  per box under a key of their own; with them in the style, a hover re-keyed
  every paint value of the box and the proved hover went from 4.7 to 5.4 ms.
- **Selector chains (5.2, first part)**: each chain step joins `par`,
  `anc`, `prevsib` or `earlier` by its combinator; the `rel_by`/`rel_of`
  copies (7.7k facts in the History open) are gone; `selfanc` only of the
  elements it is read from.
- The fast evaluator reads a record field (a chain of fst/snd) in one
  closure, and keeps index buckets of up to 8 facts as lists.

The History open now derives 35k facts in strata over 0.3 ms (91k before). Real benchmark
(render-only biggest update, median ms; machine under some load):

| | Chromium | olr fast | olr proved |
|---|---|---|---|
| History open | 13.2 | 100-140 | 200-215 |
| Jump step | 2.5 | 35-49 | 56-90 |
| hover / key / wheel | 6.5 / 3.4 / 11.1 | 2.7 / 1.3 / 2 | 6.1 / 1.1 / 2.3 |

Engine only (`olr_tool`, Windows, quiet): History open 97-104 ms fast, 145-155
proved; the Jump step about 35 fast. What the History open's time is now
(fast, ms): layout 26, paint and geometry 19, selectors 16, text 8.5, the
ancestor relations 2, other 24. Tried and dropped: GC settings (`o=200`,
`o=400`, a 1M minor heap: no gain).

## Earlier measurements, before the current capture

The sections below preserve the earlier experiment's measurements and
design discussion. Its workload, builds and browser timer differ from the
current measurements above; its input-speed comparison is not a claim
about every present-day interaction.

- **Every input-to-frame interaction in that earlier run was faster than Chromium**:
  hover, clicks, wheel, keys and typing, on both evaluators (the proved one,
  and more so the fast one).
- **Updates that change much of the page are not**: opening the History
  dialog (about 750 new elements) takes 130-160 ms of olr work where
  Chromium needs 13-21 ms; the Jump step that swaps History out for the Jump
  dialog takes about 45 ms where Chromium needs 2.5 ms.
- The reason is volume, not any one hotspot: olr derives about 120 facts per
  element (after this round's redesign; it was 210), each at about 1.1 us in
  the fast evaluator (GC about 40% of that). Removing a subtree costs about
  what building it did, because a counting evaluator un-derives what a
  browser simply detaches.
- **Closing the gap needs both fewer derivations per element and a cheaper
  derivation.** The largest remaining families are the cascade (about 30%
  of the History open's derivations), the element tree and selector
  matching (about 30% together) and text (about 10%); layout is few
  derivations but expensive ones. Sections 4-7 describe the changes, with
  what each is expected to save.

## 1. How it is measured

The benchmark drives the same 52 steps (`scratchpad olr/bench_steps.txt`:
open History, hover rows, turn the wheel, Escape, open Jump, type, ...) in
both paths:

- **Chromium**: terminol in ol-desktop's WebView2, driven over the DevTools
  protocol (`WEBVIEW2_ADDITIONAL_BROWSER_ARGUMENTS=--remote-debugging-port=9333`).
  Input latency is measured in the page: an input's `timeStamp` to the next
  `requestAnimationFrame` plus a `setTimeout`. An update's latency is a DOM
  change (MutationObserver) to the next frame.
- **olr**: `OL_NATIVE_BENCH=steps.txt OL_NATIVE_TRACE=1 ol-desktop terminol.olapp --native`
  runs the same steps through the host's event path; the trace's
  `paint: ..., total X ms` lines time each frame from the event (or the page
  change) to after the paint. `OL_FAST=1` selects the fast evaluator.
- `lat_report2.py LAT.json OLR.log` puts them side by side. Chromium's
  update timer starts at the DOM change, after the app has computed its page;
  olr's frame includes the app's page computation (`page: X ms`, up to 90 ms
  for History), so the report also gives olr's updates without it ("render
  only"). The numbers below are render only.
- Engine-only timings: `olr_tool PROG.olc TICKS` replays a recorded trace
  (`OL_NATIVE_DUMP=FILE` records one from the real app). `OLR_FAST=1` uses
  the fast evaluator, `OLR_FASTCHK=1` runs both and compares every tick's
  outputs, `OLR_FASTPROF=1` times each stratum and counts its solutions.
- Everything timed goes through `benchq`; the machine is shared, so A/B runs
  alternate within one process run and compare medians. Expect 10-30% noise
  between separate runs.

## 2. Where it stands

terminol, Windows, input to frame, medians in ms (render only for updates).
"Proved" is the default evaluator (IVM over the proved core); "fast" is
`OL_FAST=1`.

| interaction | Chromium | olr, proved | olr, fast |
|---|---|---|---|
| hover a row | 6.5 | 5.8 | 2.6-2.8 |
| click (first frame) | 3.8 | 3.2-3.5 | 2.1-3.5 |
| wheel | 11.1 | 1.8 | 1.9 |
| key | 3.4 | 1.0 | 1.2-1.8 |
| typing | 3.2 | 0.9 | 1.3 |
| Jump dialog (biggest update) | 2.5 | about 50 | about 45 |
| History list (biggest update) | 13-21 | about 220 | 130-160 |

Engine only (`olr_tool`, Linux, pinned, the recorded trace `real5`), ms:

| tick | proved | fast |
|---|---|---|
| first tick (page, stylesheet) | 260-300 | 160 |
| History open (750 elements in) | 230 | 133-140 |
| Jump open (8 elements in) | 45 | 12 |
| History closed (Jump in) | 50-60 | 44-50 |
| hover (average) | 4.2-5.0 | 0.8-0.9 |

## 3. What was done (this round)

Measured effects are on the tick they target; all changes keep the outputs
identical on the recorded traces (`outcmp`, and `OLR_FASTCHK` for the fast
evaluator).

The proved core (`theories/`, extracted to `runtime/core/oc_core.ml`):

- **Head relations kept sorted** (`IvmTick.v`: `hsorted`, carried in
  `cinv`): a maintained stratum takes its previous output as it is, adds its
  new one without re-checking its order (`rm_add_s`), and a changed head's
  per-tick difference is one merge (`dl1s`) instead of two sorts and two
  merges. Hover -11%.
- **A single-head stratum's output goes in as one run** (`rm_out`, proved
  equal to grouping by relation). Hover -6%.
- **Indexes by two columns only where they pay** (`Rules.v`: `cols_pay`,
  first-key runs averaging more than six facts). Hover -7%, Jump -6%.

The host (`desktop/`):

- DirectWrite text layouts cached by (format, line height, text); the hover
  settle after a click (olr's `again`) drawn after the paint, not before; the
  renderer's page worked out again only when the app's page changed; region
  numbers formatted only for regions; layers worked out once per frame.

olr (`olr.ol`, `gen_levels.py`):

- Dynamic selector chains walk down from the matched ancestor (`rel_of`),
  `matched` keyed by element, selector candidates found from the element's
  side (`kca`, `kcat`, `kcu`), border colours by side (`bside`) and colours
  parsed once per value (`colv`), border colours only for bordered boxes,
  `vdep` from each distinct value's test, a cheap "the geometry under the
  pointer changed" test (`hmoved`), paint outputs keyed by box (`pfill`,
  `ptrun`, `pstroke`) so rechecks are lookups.
- **Level-wise passes instead of per-ancestor relations**: position against
  the window (`axl`), translate sums (`tsl`), positioned count (`lfl`),
  opacity (`opl`), scroll offsets (`sfl`), inherited paint values (`ivl`),
  layer (`lyl`), clips (`cll`), document order (`bcl`), and the element
  tree's reach, ancestors and depth (`erl`, `ancl`) instead of joining
  ancestor steps 1, 2, 4, ... 32 apart. The History open went from 160k to
  91k solutions (fast evaluator: 186 to about 135 ms).

The fast evaluator (`runtime/fast/fast.ml`, unverified):

- Relations as hash tables of facts with derivation counts; indexes on any
  column set, built on first use (and right after the first tick) and kept
  as facts come and go; facts carry their hash (`fk`); counting maintenance
  per changed literal (literals before it as they are now, after it as they
  were); negation by existence flips; aggregates by per-group multisets;
  large changes recomputed and diffed (indexes then rebuilt lazily); a
  greedy join planner; expressions compiled to closures over a slot array.
  It agrees with the proved evaluator on every tick of the recorded traces.

Tried and dropped (no gain or a loss): changing IVM's fallback ratio (2, 4,
16, 32; 8 is best), counting changed inputs in the fallback limit, bigger
minor heaps, compiled rechecks in the proved core (+3% hover, -15% Jump),
dropping two-column indexes entirely (hover -15%, Jump +10%), memoizing
background colours.

## 4. Where the time goes now

### The History open (fast evaluator, 133-160 ms)

Strata over 0.3 ms account for about 136 ms and 91k solutions:

| family | solutions | ms |
|---|---|---|
| cascade: `applies`, `decls`, `sbest`, `win`/`pwin`, `bdecl`/`pdecl0`, the `var()` chains, `pv`/`ppv`, `plist` | 34.5k | 33 |
| element tree and ancestors: `anc`, `selfanc`, `rel_by`/`rel_of`, `erl`/`ancl`, `earlier`, `sib` | 16.6k | 15 |
| selectors: `cand`, `meets`/`holds`/`fails`, `good`, chains, `matched` | 10.1k | 18 |
| text and glyphs: `gw`, `tg`, `tgl`, lines | 9.4k | 8 |
| geometry and paint: `axl`, `geo`, `cll`, `drawn`, `pfill`, `ptrun`, `zorder`, `order` | 6.9k | 21 |
| layout levels: `fr`, `frg`, `hb`, `isz`, `it2`, `it3`, kids lists | 5.8k | 29 |
| other | 7.4k | 14 |

Two kinds of cost are visible:

- **Volume**: about 1 us per solution (allocation of the head fact, its
  hash, the count table, the indexes; GC is about 40% of the profile). The
  cascade and the ancestor families are volume.
- **Expensive expressions**: the layout levels are few solutions but each
  runs a fold over a parent's children (`arun`, `brun`: open a box, apply a
  child, close the box), interpreted by closures; `order` sorts every box's
  path in one aggregate (6 ms, and every insertion renumbers every box).

### The Jump step (History out, Jump in; 44-50 ms)

About 750 elements leave. The fast evaluator recomputes each stratum whose
reads changed by more than a quarter (here, nearly all of them) and diffs it
with what it had: the cost is the remaining page's derivations (about 16k,
12k of them the cascade) plus removing about 60k facts. Chromium detaches a
subtree and styles 8 new elements.

### Hover and clicks

Already faster than Chromium. In the proved evaluator a hover tick is about
90 strata at a floor of 30-50 us each (index rebuilds of changed relations,
linear passes over sorted lists); in the fast one it is under 1 ms.

## 5. Fewer derivations: changes to olr

Each of these keeps olr's outputs identical (checked on recorded traces),
and keeps it a plain ol program that `ol build` proves and both evaluators
run.

### 5.1 Style sharing (the cascade, about 30% of a big tick)

Today every element derives its declarations property by property:
`matched` (element, rule) -> `applies` (element, property, rank, value) ->
`decls` (one sorted list per element) -> `sbest` (the winners) -> `win`
(without dynamic overrides) -> `bdecl` (per box) -> three rounds of `var()`
substitution (`vf1..3`, `vval1..3`, `sv1x..3x`) -> `sv3` -> `pv`
(longhands) -> `plist` (one list per box) -> `lrm` (a layout record per
distinct list, already shared). The paint properties have the same chain
(`pwin` ... `ppv`). For the History list, the 750 rows are a handful of
kinds of element styled the same way, so almost all of that work is
repeated.

The design: compute a **style signature** per element, and everything up to
`plist`/`ppv` once per signature.

- `msig(k, y, s)`: `s = (collect((ri, si)) of matched rules, the style
  attribute or "", the var scope)`. The **var scope** is the nearest
  ancestor-or-self element that declares any custom property (`cvar`), which
  determines every `var()` value: no element between the element and it
  declares one. Elements with the same signature have the same declarations
  and the same substituted values.
- Per signature: `sapplies(s, pe, prop, rank, value)` from the rule list in
  `s` (and the style attribute's declarations), `sdecls`, `ssbest`, the
  `var()` substitution with the scope's custom properties, `spv`, `splist`.
  Facts: distinct signatures (a few dozen) times properties, instead of
  elements times properties.
- Per element, only what differs: dynamic overrides (`dover`/`dwin`, a few
  facts), pseudo-elements (keyed by signature too), and the elements whose
  style attribute makes them unique.
- The consumers of `pv`/`ppv`/`plist` (`blr`, `lrm`, `bgc`, `fg` through
  `ownip`, `bcol`, `opv`, `tr`, ...) read through `bsig(b, y, s)` plus the
  per-signature relation, or a per-box view that is materialized only for
  the properties paint needs per box. Getting this boundary right is the
  bulk of the work: every consumer of a per-box property must either move to
  the signature or keep a cheap per-box copy.
- Dynamic selectors (`:hover`, `:focus`, ...) stay per element: they change
  few elements, and `dover`/`dwin` already isolate them.

Expected: the History open's cascade from 34.5k to about 3k derivations
(minus about 30% of the tick); the Jump step's recomputed cascade likewise
(most of its remaining 16k). Risks: `cvar` itself comes from `win`, so the
scope's custom properties must be computed per element that declares them
(few) before the signatures; `!important` and inline styles must stay in
the ranks exactly; pseudo-elements' declarations depend on `pe`.

### 5.2 Selector matching without the ancestor relation (about 15%)

`anc` (each element and each ancestor), `rel_by`/`rel_of` (the same by
combinator, both ways), `selfanc`, `earlier` exist so that a compound's
match can join with its ancestors' or earlier siblings' matches. Browsers
do this by walking up from the candidate, with a Bloom filter of the
ancestors' ids, classes and tags to reject most selectors without walking.

In olr, the walk-up can become a level-wise pass (as `gen_levels.py` now
does for boxes): for each element, the set of (rule, selector, compound)
whose chain to the right is already satisfied by an ancestor, passed down
from the parent. Only compounds that some descendant candidate needs have to
be carried: the selectors whose subject compound has candidates below. A
first cut that is simpler: carry, per element, the set of class/tag/id names
of its ancestors (the Bloom filter as an exact set, `collect` per element
from the parent's set plus the parent's own names), and reject a descendant
selector at `cand` when its ancestor compounds' key names are not all in
the set. That leaves `rel_by " "` only for the candidates that survive.

Expected: most of the 16.6k element-tree derivations and a part of the
selector family. Risk: `:hover` on ancestors (`hov`) and `app_field`
(fields in a form) also read `anc`/`selfanc`; they can read the level
relations (`ancl`) directly, since they need few elements.

### 5.3 Text: glyph widths per run, not per glyph (about 10%)

`gw`/`tg`/`tgl` are per glyph of every text: a 30-character label is 30
facts in each. A run's width (and its line breaks) depends only on (font,
size, text, available width). Keying the measurement by distinct text (as
`lrm` keys layout records by distinct declaration lists) would leave one
fact per distinct text instead of one per glyph per box; the History list
repeats most of its labels.

### 5.4 Paint order without renumbering every box

`order` collects every box's path into one sorted list and `oi` numbers the
boxes by position in it; `zorder` multiplies that out. Inserting one box
renumbers every box after it, so every `drawn`, `pfill`, `ptrun` after it
changes: the History open changes every output fact even where nothing
moved. Two options:

- Emit the path itself (`bcl`, already a list) as the sort key and let the
  host sort the display list lexicographically (the host already sorts by z;
  `fill`/`text_run` would carry a key instead of an int).
- Number boxes within their parent only (`bkey` is that already) and have
  the host compose keys; again the host sorts.

Expected: the 6 ms `order` aggregate goes, and ticks that insert or remove
boxes stop rewriting every output after the change (this matters most for
the Jump step and for list updates).

### 5.5 Layout: fewer, cheaper passes

The layout levels are 5.8k solutions but 29 ms: each parent's children are
folded through `open_box`/`apply_child`/`close_core`, functions with dozens
of `let`s over records built of pairs, interpreted. Options, cheapest first:

- Keep the fold but give it fewer, flatter records (records as nested pairs
  make every field access a chain of `fst`/`snd`; a field read costs more
  than the arithmetic it feeds).
- Lay out a list's rows once per distinct (item kind, text, width): a list
  of 750 rows of a few kinds lays out a few kinds of row. This is style
  sharing for layout, keyed by `lrm`'s record and the text.
- Move the hot layout functions into the evaluator as built-ins (as `px` or
  `canon` are), proved equal to their ol definitions where they are used,
  or trusted like the string built-ins.

### 5.6 Removing a subtree

The Jump step is mostly History leaving. The counting evaluator removes a
fact by finding every derivation it had; the full-recompute fallback instead
recomputes what stays. Both are proportional to the page, not to what
changed. Two olr-side changes reduce it (5.1 and 5.4 reduce how much is
recomputed); the engine-side one is in 6.3.

## 6. A cheaper derivation: the fast evaluator

### 6.1 Allocation and hashing (about 40% of a big tick)

Every solution allocates its head fact (a list), its `fk` record, a count
cell, index buckets, and a slot environment per plan run; the GC then
promotes most of it, because the tables that hold it are old. What would
cut it:

- **Look up before allocating.** Hash the head's values as they are
  computed and probe the count table with (hash, values) without building
  the fact; allocate only for a fact that is new. Most facts in a
  recompute already exist. This needs an open-addressing table of our own
  (OCaml's `Hashtbl` cannot look up by a different key type).
- **Facts as arrays**, not lists: one block per fact, constant-time column
  access for keys and matching.
- **Interned strings**: relation names, property names, element keys and
  class names as small ints (one table per evaluator), so hashing and
  equality on them are integer operations. Strings are most of the values.
- **Index buckets as arrays or intrusive lists** instead of one hash set
  per key (each small set is a hash table record and an array).
- Measure the GC settings again once allocation is down; with fewer
  promotions, a larger minor heap may start to pay.

### 6.2 Code generation for rules

The plans are interpreted (closures, a slot array, `match_cols` per
column). Generating OCaml source per rule and plan (one function per seed
position, with the joins as nested loops over typed buckets and the
expressions inlined) removes the closure calls and makes the matching
specific to each atom. olr's layout and string functions (5.5) would also
compile to direct OCaml. Expected 1.5-2x on the solving part, more on
expression-heavy strata. The generated code is checked the same way as the
evaluator (`OLR_FASTCHK` on recorded traces).

### 6.3 Large deletions

When a stratum loses most of its facts, the evaluator recomputes what stays
and diffs. If relations knew their **owner key** (the element or box a fact
is about: the first columns of most olr relations), removing elements could
drop their facts by key directly, and only facts that depend on more than
their owner (aggregates over children, parents' heights, siblings) would be
recomputed. The owner of each relation can be inferred from the rules (a
relation whose every rule's head key comes from a body atom keyed the same
way) or declared.

### 6.4 Incremental recursion

The level-wise passes exist because recursion through the tree is costly in
both evaluators (a recursive stratum is saturated from scratch). Counting
works for recursion whose derivations are acyclic (a tree is), if a change
is propagated through the stratum in rounds; with that, `ancl`, `axl` and
the other passes could be one recursive rule each, with no depth limit
(the levels stop at 24 boxes and 33 elements deep).

### 6.5 Snapshots of repeated pages

Opening a dialog and closing it returns to a page the evaluator has already
derived. Keeping the evaluator's state from before a big change and, when a
later tick's inputs and state are close to it, restoring it and maintaining
only the difference, makes closes and re-opens cost about what the
difference does. Snapshotting needs persistent (or copy-on-write) tables,
or a copy taken in idle time.

### 6.6 Parallel strata

The strata form a DAG; independent ones could run on OCaml 5 domains.
Lazily built indexes and memoized deltas would have to be built before a
level runs (they are written while reading). The machine has 20 cores; big
ticks are wide in the cascade and the selectors. Expected 2-4x on big ticks
if the DAG is wide enough; nothing on small ones.

### 6.7 Making the fast evaluator proved

It is unverified today; its agreement is checked tick by tick on recorded
traces. Two routes to a guarantee: prove counting maintenance in Rocq (the
proved IVM already proves delete-and-rederive against recomputation; the
counting version needs derivation counts in the semantics), or run it with
the proved evaluator as a checker in tests and in a debug mode of the app
(translation validation per tick).

## 7. The proved evaluator

The proved evaluator is the default and the reference. Its per-stratum floor
(about 30-50 us, about 90 strata per hover) comes from:

- **Indexes rebuilt from scratch when a relation changes** (about 40% of a
  hover tick): the IVM proofs state that the maintained map equals the
  recomputed one exactly (Leibniz equality), indexes included, so an index
  cannot be patched or kept across a change. Stating the theorems up to
  "same facts in every relation, indexes correct" instead would let an
  index be updated by the change; this changes most statements in
  `IvmTick.v` and `IdMap.v` (see `storage_redesign.md`).
- **Linear passes over sorted lists** per changed relation (merging,
  comparing, grouping by relation): relations stored as balanced trees or
  partitioned by first key make these logarithmic; `storage_redesign.md`
  has the design and its proof cost.
- **Candidates and rechecks** interpreted (environments as association
  lists); compiling them (as the full recompute already is) was measured
  at +3% hover and -15% Jump, so it is not the next step.

## 8. What to expect

| change | History open | Jump step | hover |
|---|---|---|---|
| now (fast) | 133-160 | 44-50 | 0.8 |
| 5.1 style sharing | -30% | -30% | ~ |
| 5.2 selectors without `anc` | -10-15% | -5% | ~ |
| 5.3 text per run | -5-10% | ~ | ~ |
| 5.4 paint order keys | -5% | -10-20% | ~ |
| 6.1 allocation, interning | -30-40% | -30% | -20% |
| 6.2 code generation | -20-30% | -20% | -20% |
| 6.3 owner-keyed deletion | ~ | -40% | ~ |

Together these plausibly bring the History open to 30-50 ms and the Jump
step to 5-10 ms: within a few times Chromium (13-21 and 2.5), not equal to
it. Equal would take the browser's own shortcuts: styles shared by
construction rather than by signature, layout skipped for content that did
not move, paint by retained layers. olr's facts can express each of those
(sections 5.1, 5.5 and 5.4 are first steps toward them).
