# ol against TypeScript, written by the same small model

Run on 2026-12-24: ol v0.1.0 (the Windows build released on 2026-12-19, since replaced), TypeScript 7.1.2 on Node 24,
`claude-haiku-5-5` through Claude Code headless. 100 scored runs, 50 per language.

**Result: no difference in correctness, and ol cost 3 to 5 times as much.** Every program in
both languages passed its check, broke no rule and answered every hidden request right.
This test gives no support to the claim that ol makes a coding agent's programs more
correct. It also cannot rule it out for larger programs: both languages were at the ceiling.

| | ol | TypeScript |
|---|---|---|
| Five tasks from scratch, three times each: all right | 15/15 | 15/15 |
| Five chains of a first version and six changes: all right | 35/35 | 35/35 |
| ...of which pass `check` and break a stated rule | 0/35 | 0/35 |
| Median time, from scratch / per step of a chain | 128 s / 107 s | 44 s / 28 s |
| Mean cost at API prices, from scratch / per step | $0.04 / $0.03 | $0.01 / $0.01 |

`python report.py` prints the tables per task and per change; `results.jsonl` has every run.

## What was compared

- **From scratch**: the five tasks of `../tasks`, with their hidden HTTP tests less the
  checks that read ol source.
- **A series of changes** (`office/`): a ticket office with five rules, then six change
  requests, each made by a fresh session that sees the code, the original task and the
  earlier changes. Refund, send, seats and cancel can break an earlier rule (a balance
  limit, seats below tickets sold) that the change request does not mention. Price and
  list cannot.
- Each step is scored by 29 scenarios (9 of them traps) and 3 random sequences of requests
  against a model (`office/oracle.py`), and by reading the rules off the server's answers.
  The scorer passes a reference at every step and fails each of five planted bugs.
- The measures were written down in `report.py` before the first scored run.

## What the ol runs showed

- **The prover does not seem to have caught a real bug.** In the change series `check`
  refused 66 programs: 28 over one reply per request or every request answered, 16 over
  one row per key, 14 over syntax, names or types, and 8 over an `always` rule. In all 8 the
  refused rule already had a guard (`not cancel_over(name)`, `b + paid <= 1000000`) or the
  counterexample was a state the program cannot reach. The other 58 were not looked into.
- **Passing `check --strict` does not mean every rule is stated.** Chain 4 never states
  "sold is at most seats": it counts tickets in a view, and a property of state can only
  use its own row's columns. The model said so in its reply. The rule held in every test,
  but nothing proves it. The other four chains keep a `sold` column and prove the bound.

## Limits

- One small model, small programs (80 to 250 lines), five chains. Steps of one chain are
  not independent, so 0 of 35 is weaker evidence than it looks.
- The author of the change series chose traps that suit ol. TypeScript passed them anyway.
- In TypeScript's favour: state in memory, its own test scripts, and a model that has seen
  far more TypeScript than ol. Both languages always had the full list of rules in front
  of them, which a real repository often does not give an agent.
- Neither part measures databases, migrations, concurrency or review effort.
- A first batch (73 runs) was thrown away for two faults of the harness: joined commands
  were refused and three ol runs gave up on `check`, and leftover test files failed two
  TypeScript checks. No program in it was seen to break a rule either.

## Running it

Needs the v0.1.0 Windows release unpacked in `~/.cache/ol-ts-compare/ol`, `typescript` and
`@types/node` installed in `~/.cache/ol-ts-compare/tsenv`, `psutil`, and a signed-in `claude`.

    python office/oracle.py            # the model and the scenarios agree
    python runner.py all 3 5 --jobs 4  # skips finished runs, so it can be stopped
    python report.py --copy
