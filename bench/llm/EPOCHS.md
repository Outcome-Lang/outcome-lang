# Epochs

> Historical evaluation record. Results and outstanding notes describe these
> epochs, not the current language. See [the reference](../../docs/language.md).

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
- Claude Haiku (subagent) solved all five too (after the polls test was fixed to ask for
  the two keys the task names), with a median of 7 checks to a proved program against
  Sonnet's 3. Its failed checks were mostly keys (30 first errors) and answers (8).

Final numbers (`runs/epoch-00/summary.md`): 27B solve 0%, mean score 37%, proved 11%;
35B-A3B 0% / 14% / 9%; 9B 0% / 0% / 0%; Haiku and Sonnet 100%. The fal account ran out
of credit during the extension to reservations and tickets, so the 27B has only the
first three tasks, and 18 runs are left out as API failures (they never reached the
model). With the Qwen models paused, the Claude subagents carry epochs 1 to 3, and for
them the measure that moves is not the solve rate (at the ceiling) but how many checks
it takes to get to a proved program, and which errors they are.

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

## Epoch 3: main's types and routes (merge 59e56b7)

Not written for this experiment: main grew, from a critique of the language, most of
what the models had been missing, and this epoch measures it as is.

- `route POST "/poll/{id: int}/vote/{oid: int}" => vote.` decodes a request into a
  command view `vote(rid, id, oid)`, a `vote#bad(rid)` for a request of its shape whose
  values do not decode, and `unrouted(rid)` for a request of no route's shape; the
  compiler adds and proves `answers` for each. No more segment routing, restating routes,
  or catch-all 404s kept in step with them.
- `add` / `update` / `delete` / `keep R.` for keyed state: no hand-written `next` rules,
  and the key's proof follows from their shape.
- `refine Title = str where len(value) > 0 && len(value) <= 200.`, newtypes, enums with
  values, `result`, exhaustive `match`.
- Keys proved through views (`Static.unfold_rules`, proved in Rocq): the verified
  version of half of epoch 2's unfolding.
- `int(s)` is an `option<int>` (`some(n) = int(s)` in a body).

The merge kept epochs 1 and 2. Two things it showed:

- `some(n) = int(s)` hid from the checker that `n` is a function of `s`, so two rules
  reading one segment no longer had one `n` (the tickets reference stopped proving). It
  now compiles as the route decoder does (`n = %parse_int(s), show(n) == s`).
- A test in main broke `notes` on purpose (a sign-in that does not replace an old
  session) and expected `key session(token)` to fail; with epoch 2's unfolding it
  proved, correctly: the sign-in view requires a fresh token. The test now breaks both.

Polls written with routes, `refine`, `add`/`update`/`keep` (`pending/polls-routes.ol`)
is about 75 lines against the reference's 130, and proved after one change: a 405 for
other methods, written `unrouted(rid), request(rid, m, _), m != "GET", m != "POST"`,
does not prove (the answers checker does not relate `unrouted` to the request it
stands for); a view `odd_method(rid)` read with and without `not` does.

## Haiku on epochs 2 and 3

Every Haiku run solved its task, so the measure is failed `ol check` runs before the
first proved program (`analyze.py`: "failed checks before a proof"):

| epoch | bookmarks | polls | inventory | reservations | tickets | mean | runs |
|---|---|---|---|---|---|---|---|
| 0 | 7 | 7 | 7 | 12 | 12 | 9.0 | 5 |
| 2 | 3 | 3 | 8 | 8 | 8 | 6.0 | 5 |
| 3 | 2, 0 | 1, 5 | 2, 2 | 2, 2 | 6, 7 | 2.9 | 10 |

No Haiku run in epoch 3 used `route`: they routed by hand with `segment`, used `add` /
`update` / `keep` and `answers ... else`, and spent their failed checks on the same
thing, proving their reply rules disjoint (restating each route in every reply rule).

## Epoch 4: routes first (9269806)

LANGUAGE.md now opens with a server that proves as written (`examples/notes/server.ol`:
routes, `refine`, `add`/`update`/`delete`/`keep`, the empty `collect`, 405 through a
view), with what makes it prove. Errors for an undeclared platform relation print the
declaration to add, and the rules `answers ... else` makes say what they are instead of
`(rule)`. (The recipe's notes server, a flag toggled and items deleted, is close to the
bookmarks dev task; the held-out tasks are the fair test.)

Haiku, one run per task: bookmarks 1, polls 2, inventory 7, reservations 3, tickets 8;
mean 4.2 against epoch 3's 2.9. So no better, and within the noise of one run per task
(epoch 3's two tickets runs took 6 and 7). Routes were used in bookmarks, polls and
tickets, not in inventory or reservations, and the reasons are specific:

- inventory answers 404 for a missing item before 400 for a bad amount, and a route's
  `#bad(rid)` keeps none of the decoded values (not the item's name), so routes cannot
  say it; the run routed by hand.
- reservations tried route views and then gave up on them for hand routing, after
  answers proofs that failed when a reply rule read a route view together with other
  conditions.
- polls and tickets wrote `answers request(rid) by ...` beside their routes, which does
  not prove (each route's own answers do), and lost a check to it; `length(q)` on a
  refined `Question` is a type error whose message does not say `q.value`.

Epoch 4 shows that putting the recipe first gets routes used, but not that it makes
programs prove sooner. The next changes are in the compiler: say `.value` in that type
error, and say why `answers request` beside routes is not needed.

## Epoch 5: two messages (07670c4), and three trials of epochs 3 to 5

Epoch 5 is epoch 4 with two messages: a refined value where its base type goes says
`x.value`, and `answers request` beside routes, when it fails, says the routes' own
answers already cover every request (both had cost epoch 4 runs a check).

With three Haiku runs per task (failed checks before a proof; a run that never proved
counts all its checks):

| epoch | bookmarks | polls | inventory | reservations | tickets | mean | median | solved |
|---|---|---|---|---|---|---|---|---|
| 3 | 2, 0, 2 | 1, 5, 1 | 2, 2, 1 | 2, 2, 1 | 6, 7, 2 | **2.4** | 2 | 15/15 |
| 4 | 1, 1, 2 | 2, 2, 2 | 7, 1, 3 | 3, 12, 7 | 8, 2, 3 | 3.7 | 2 | 15/15 |
| 5 | 1, 2, 1 | 1, 1, 3 | 12, 7, 15 | 12, 8, 1 | 2, 4, 2 | 4.8 | 2 | 14/15 |

The typical run is the same in all three (median 2). What differs is the tail, and it is
all in the two held-out tasks with state that a request both reads and changes
(inventory, reservations): epoch 3 never took more than 2 checks on them, epochs 4 and 5
took 7 to 15 in five of twelve runs, and epoch 5 has the first unsolved run since epoch 0
(inventory t3: 15 failed checks, did not prove).

The reports say why. With the routes recipe first, runs start with routes, and on these
two tasks routes do not fit: a reply must look up state by a decoded value before
deciding between 404, 400 and 409, `#bad(rid)` has none of the decoded values, and
`answers ... else` beside routes broke the routes' answers (a bug in epoch 2's rewrite,
fixed after epoch 5 in 06014ef). The runs that took longest tried routes, fought them, and
went back to matching segments by hand; most final programs on these tasks have no route.
On the HTML tasks (bookmarks, polls, tickets) routes were used and cheap.

So putting routes first made the easy tasks no easier and the hard ones harder. The
message fixes in epoch 5 worked where they applied (runs quote them and act on them) but
are small next to that. What would help instead, from these runs:

- routes that fit lookups: `#bad` keeping the values that decoded, and the 404 / 400
  order of a route with a state lookup written once;
- `answers ... else` and routes together (fixed, unmeasured);
- `=` bindings in reply rules, which the verified answer checker cannot use (several
  runs moved bindings into views to get around it): a compile-time rewrite writes them in
  (`inline_binds`, written, not yet built: the machine ran out of memory for the link);
- the recipe saying when not to use routes, or showing a hand-routed stateful endpoint
  next to the routed ones.

## Epoch 6: routes that fit lookups (7aae6f0, with 06014ef)

From epochs 4-5's slow runs: a route's `#bad` fact now carries the route's `str` path
values (`add#bad(rid, name)`), so a reply can look up what the request names before
saying what was wrong (404 before 400); each route's view has `key name()` (one a tick),
so an update from a route's values proves its key; `x = e` in a reply rule is written in
where `x` is used (the verified answer checker refuses rules that bind); `answers ...
else` beside routes works (06014ef); and the recipe says not to write `answers request`
beside routes, and to put replies that depend on one fact's value in one rule.

| epoch | bookmarks | polls | inventory | reservations | tickets | mean | median | solved | used routes |
|---|---|---|---|---|---|---|---|---|---|
| 3 | 2, 0, 2 | 1, 5, 1 | 2, 2, 1 | 2, 2, 1 | 6, 7, 2 | 2.4 | 2 | 15/15 | 0 |
| 4 | 1, 1, 2 | 2, 2, 2 | 7, 1, 3 | 3, 12, 7 | 8, 2, 3 | 3.7 | 2 | 15/15 | 10 |
| 5 | 1, 2, 1 | 1, 1, 3 | 12, 7, 15 | 12, 8, 1 | 2, 4, 2 | 4.8 | 2 | 14/15 | 10 |
| 6 | 0, 0, 1 | 0, 2, 1 | 2, 5, 7 | 13, 4, 14 | 0, 0, 1 | 3.3 | **1** | 15/15 | 13 |

Seven of fifteen runs proved on the first or second check (no epoch before had more
than five), bookmarks and tickets went to 0-1, and inventory came back from 7-15 to
2-7 with routes. Reservations did not: its replies join two kinds of state on the
room's name (`room(name, cap, n)` with `booking(name, who)`), and the verified answer
checker (Answers.v, `fire`) cannot use a rule whose facts share a variable the request
does not give. Every slow reservations run in every epoch hit that, and rewrote around
it (one state fact per rule, the other negated, or a view per request). That is a limit
of the proof, not of the docs or the compiler, and the next thing to fix is in Rocq.

What else the runs ran into, smaller: helper views between a route's view and the reply
hide the route again (two runs went back to hand routing over it); int path values are
not in `#bad` (one run typed its poll id `str` to keep it); the checker does not know
`length(s) >= 0` (`length(n) == 0` leaves a gap that `< 1` closes).

## Epoch 7: the answer checker reads looked-up facts' columns (66c956f)

Every slow reservations run of every epoch had the same cause: a reply such as
`book(rid, name, who), room(name, cap, n), n < cap` could not be used by the verified
answer checker (Answers.v, `fire`), since `cap` and `n` come from the room fact, not the
request; the runs rewrote around it for 5 to 14 checks. Now each fact a reply looks up
has a witness, the first fact that answers its query, whose columns are atoms of the
checker (`AF (S k) i`, typed from the query's relation for base types), and a rule whose
conditions hold of the witnesses fires with them. The soundness proof (`fire_core`,
`answer_sound`, and everything above) goes through with no new axiom; the proof cache's
slice keeps the relations a reply looks up. Messages name the case in those columns
(`no rule answers a book where: room.n >= room.cap, there is room(name, _, _), there is no
booking(name, who)`) and no longer list rules that answer another route.

| epoch | bookmarks | polls | inventory | reservations | tickets | mean | median | held-out mean | used routes |
|---|---|---|---|---|---|---|---|---|---|
| 3 | 2, 0, 2 | 1, 5, 1 | 2, 2, 1 | 2, 2, 1 | 6, 7, 2 | 2.4 | 2 | 2.8 | 0 |
| 6 | 0, 0, 1 | 0, 2, 1 | 2, 5, 7 | 13, 4, 14 | 0, 0, 1 | 3.3 | 1 | 5.1 | 13 |
| 7 | 0, 1, 2 | 1, 1, 0 | 2, 5, 7 | 5, 4, 4 | 2, 1, 2 | 2.5 | 2 | 3.6 | 15 |

All fifteen runs used routes and all solved; reservations went from 13, 4, 14 to 5, 4, 4,
and no run took more than 7. What the runs still spent checks on: an update from one
route and another from a second route clashing on a key (each run found the checker's
own suggestion `not book(_, name, _)`), now added by the compiler (6286903, after epoch
7); a reply reading a `collect` view without its route view (the suggested fix points
elsewhere); `length(name) == 0` leaving `length < 0` open (the checker does not know a
length is never negative); refined values needing `.value`; and several runs typed an
int id `{id: str}` to keep it in `#bad`.
