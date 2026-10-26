# Epochs

What each epoch changed, the evidence that led to it, and what it did. Numbers are in
`runs/epoch-NN/summary.md` and `results.jsonl`; the tracker page charts them.

## Epoch 0: the baseline (main 5a6d96d)

The language as it was: LANGUAGE.md written for people, error messages written for
people, and a checker that proves keys and `answers` rule by rule.

**Pilot** (`runs/epoch-00-pilot`): one run of qwen3.8-27b on bookmarks. It solved it
(35/35, proved), at turn 34 of 40: nine turns looking for files the docs mention, fifteen
on syntax, naming and type errors one at a time, ten on proofs.

**Writing the references** (by hand, before any model ran) already showed the main
problem. A rule that reads a view sees only the view's columns, so a reply rule that
reads `listing(rid)` forgets that the request was a GET of `/`, and the key and answers
proofs fail. The shape that proves had to be rediscovered for each task: every reply
through one keyed view, a 404 for requests it does not cover, routes written with
`segment`, and every reply rule restating its route. `ol check --fix` made it worse,
adding `not request(rid, "GET", "/")` and the like to unrelated rules.

**The baseline runs** (3 dev and held-out tasks; then reservations and tickets):

- qwen3.5-9b never got a program to compile. Most of its failed checks (85 of 108) were
  parse errors, and the same few, each repeated for many turns: `"a" + show(i)` for
  string joining, `\"` slips that end a string early, `... ++ if c then ...` (an `if`
  needs parentheses inside an expression), `not (A && B)`, untyped columns
  (`view v(rid, x: int)`), a missing final `.` — with messages that said what was found,
  not what to write. It retried `not (A && B)` eleven times.
- qwen3.6-35b-a3b (3B active) was much the same, with more unbound-name errors.
- qwen3.8-27b compiled by about turn 13 and then spent its turns on proofs: `answers`
  (21 first errors), keys (11), properties (9). Two runs ended one test short of solved,
  with programs that behaved perfectly and did not prove when the turns ran out.
- Claude Sonnet (Claude Code subagent; the ceiling) solved all five tasks in 7 to 12
  tool calls. Its notes on what was hard name the same things: views that hide the
  route, `answers` failing on any rule that binds with `=` or joins state on a path
  parameter, and the checker not knowing there is one request per tick (it found
  `tick(rid)` with `key ...()` in `std/ws.ol`, not in the HTTP docs).
- Claude Haiku (subagent) solved most of them too, in 20-35 calls, with the same notes.

## Epoch 1: errors that name the fix (424c539, 2b2de68)

Evidence: the 9B's and 35B's transcripts, and the 27B's first fifteen turns. Every
recurring mistake now gets a message that says what to write instead:

| written | message now |
|---|---|
| `"..." ++ if s then ...`, `1 + fold ...` | if/fold inside a larger expression needs parentheses, with an example |
| `not (A && B)`, `not f(x)` for a fn | not takes one fact; `!(...)` / `!f(x)` for conditions; how to say "one of several is missing" |
| `"a" + show(i)` | `+` adds numbers; join strings with `++` |
| a stray `\` after a string ends early | the string probably ended early; or use single quotes |
| `nil` | write `nil<str>` |
| `view v(rid, x: int)` | the column rid needs a type |
| a missing `.` | expected . to end the init / rule / fn |
| `request(...)` in an expression; an undeclared name | relations are literals in rule bodies; declare it |

Two small syntax changes, because models write them anyway: strings may be `'...'` (so
HTML attributes need no escaping), and a relation declaration may end with `.`.
LANGUAGE.md had literal newline and tab characters where it meant `\n` and `\t`.

## Epoch 2: proofs that see what a model means (d503026)

Evidence: every model that reached proofs, from the 27B to Sonnet, spent its turns on
the same three things. All three are now compile-time rewrites that the verified checker
proves again, so nothing new is trusted:

1. **`answers ... else`**: a default answer. Every request is then answered by
   construction; the program's own reply rules go through `answer_response` /
   `answer_redirect` views, and what is left is the key: no two rules answer one request
   differently.
2. **One-rule views unfolded** into the reply and `next` rules that read them, so
   `adding(rid)` reads as the `request(rid, "POST", "/notes")` it stands for. Not for a
   view read under `not`, named by a property, or read by another view: the checker
   relates those by the view's name.
3. **`tick(x)` beside `request(x, ...)`, `segment(x, ...)`, `form(x, ...)`**: the platform
   gives one tick per event with the request's id (Platform.v), so two rules that read
   requests read the same one. This is the "one request per tick" the models kept
   needing for keys of state.

A naive program (views for routes, no catch-all, nothing restated) that failed both
proofs before now proves as written. Every example and reference proves as before.
