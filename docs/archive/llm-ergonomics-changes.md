# Changes made for small-model ergonomics

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../language.md).

Branch `llm-ergonomics`. These changes came from watching small models
(Qwen on fal, then Claude Haiku/Sonnet subagents) write ol programs. The
method, the per-epoch results and the reasons for each change are in
`llm_eval/README.md` and `llm_eval/EPOCHS.md`.

Metric: failed `ol check` runs before the first proved program (Haiku, 5
tasks, 3 trials each from epoch 3 on). It went from 9.0 in epoch 0 to 2.5 in
epoch 7, where all 15 runs were solved and all used routes.

## Verified core (Rocq)

- `theories/Answers.v` (66c956f): the answers checker gives a reply rule's
  conditions the columns of the facts it looks up (witness atoms
  `AF (S k) i`; `qwit`, `wext`, `fire_rest_spec` with witnesses,
  `answer_sound` re-proved). No admits. This is what let reservations-style
  replies ("full if `room.n >= room.cap`") prove.
- `theories/Cache.v`: `answer_ok_agree` and `ans_ob` restricted to the
  relations an answers obligation reads (`ans_rels`), since witness types now
  depend on those relations' columns.
- `runtime/core/oc_core.ml/.mli` re-extracted.

## Elaborator (untrusted; the verified checker re-proves its output)

- `answers … else`: a default answer (d503026). With routes, the routes'
  answers target the `answer_` views (06014ef).
- `unfold_views`: views made by a single rule are unfolded into replies and
  next rules. `tie_ticks` puts `tick(x)` beside request literals (d503026).
- `inline_binds`: a binding made with `=` in a reply is written in place,
  because the answer checker can't use a rule that binds (7aae6f0).
- `#bad` facts carry the route's `str` path values (`add#bad(rid, name)`).
  A route's view is keyed as one per tick (7aae6f0).
- `route_exclusions` (6286903): a rule reading a route view without naming
  the request also reads that routes with disjoint shapes (and its own
  `#bad`) don't hold. This removes the cross-route `update` key clashes.
  Not yet measured.
- `some(n) = int(s)` compiles through `%parse_int` (main made `int()` return
  an option).

## Error messages that name the fix

- These now point at the fix (424c539, 2b2de68):
  - `if`, `let`, `fold`, `nil`, `not`, and `+` on strings;
  - untyped columns, missing dots, `'...'` strings;
  - a `fn` used with `not`, an undeclared name.
- An unknown platform relation prints the declaration to add (9269806).
- Rules made by `answers … else` say what they are in messages (9269806).
- A refined or newtype value used where its base type goes suggests `x.value`
  or `N(x)` (07670c4).
- `answers request` written beside routes: when it doesn't prove, the message
  says the routes' own answers cover it (07670c4).
- Answer failures name witness columns as `rel.col` (e.g.
  `room.n >= room.cap`) (66c956f, 27efb52).
- Reading the routes' views gives a specific message.

## Docs and examples

- `LANGUAGE.md` opens with a "Writing a server: start here" recipe that
  proves as written, plus "Running a program" (9269806).
- `LANGUAGE.md` documents:
  - `#bad` values and route keys;
  - replies that split on a stored fact using the same pattern;
  - witness columns in Answers;
  - a fixed `new_score` example.
- `examples/notes/server.ol`: the recipe program.
- `examples/epochs/epochs.ol`: the `/llm` page tracking results per epoch
  (cab275c, 425f403).

## Tests

- `runtime/test/route_checks.ml`:
  - `#bad` values (inventory);
  - a reply splitting on a stored fact's columns (booking, 27efb52).
- `checked_outcomes.ml`, `route_checks.ml` and `requirements_checks.ml` add
  the `tick` facts that `tie_ticks` needs. The notes mutation also drops
  `not session(t, _)`.

## Evaluation harness (`llm_eval/`)

- `run_epoch.py` builds per-epoch docker images (`--build-only`, extend an
  epoch on its own commit) and runs Qwen on fal within its concurrency limit.
  It posts results to the tracker.
- `subrun.py` with `olbox.py` runs Claude Code subagents against the same
  tools.
- `analyze.py` (`fails_before_ok`, means and runs per epoch) and
  `rescore.py`.
- Five tasks: bookmarks, polls, inventory (held out), reservations (held
  out), tickets (held out). Each has a reference and a hidden `test.py`. The
  tests accept routes, `refine`, `length`, `.value` and multi-line
  declarations.
- `runs/epoch-00..07`: every run preserved. `README.md` (method) and
  `EPOCHS.md` (what each epoch changed, results tables).
- `pending/`: unmerged example programs (polls with routes, the reply-view
  notes).

## Merged in

- main's new features (routes, `refine`, `newtype`, `int()` returning an
  option, `tie_ticks` and more), with conflicts in elab, the parser and
  `LANGUAGE.md` resolved.

## Open items

- Done (2026-10-30): the verified checker knows both `length(x) >= 0` and
  `len(x) >= 0` (`Props.length_cons_ok`). Empty/nonempty reply coverage
  and rejection of an unjustified strict-positive claim are tested.
- Done (2026-10-30): a reply reading a `collect` view without its route view
  names the missing route and the missing-group case in its diagnostic.
- Possibly carry `int` path values in `#bad` (models typed ids as `str` to
  keep them).
- Measure `route_exclusions` (epoch 8).
- Qwen/fal runs are paused until the account is topped up.
