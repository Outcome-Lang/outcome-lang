# llm_eval: how well do small models write ol?

The question: can a small, fast model write a *proved* ol program, and what in the
language stops it? Each **epoch** is one version of the language (compiler, checker
messages, LANGUAGE.md). Every epoch gives the same models the same tasks, scores what
they write with hidden tests, and is kept here in full, so a change to the language can
be judged by what it did to the numbers.

`EPOCHS.md` is the story: what each epoch changed, why, and what happened.
The tracker app (`examples/epochs`, page `/llm`) charts `results.jsonl`.

## A run

A model gets, as its system prompt, all of LANGUAGE.md (about 20k tokens), and as its
task one `tasks/*/TASK.md`. It works through tools in a Docker container (`harness/`):
`write_file`, `read_file`, `list_files`, `ol_check` (`ol check --strict`), `start_server`
(`ol run` on a fresh database), `http` and `done`, for at most 40 turns. It sees no
examples and no reference solutions; only `std/` is in its directory.

Then the task's **hidden test** (`tasks/*/test.py`) checks the program: `ol check
--strict` (is everything proved?), then 30-odd HTTP requests against a fresh server
(behaviour, escaping, edge cases). A program that does not prove still has its behaviour
scored (the server runs it with `--dev`).

## Tasks

| task | what it exercises | role |
|---|---|---|
| bookmarks | HTML pages, validation, toggling and deleting by id, 400/404/405 | dev |
| polls | two kinds of state, ids in nested paths, counters | dev |
| inventory | a text API, parsing amounts, arithmetic bounds proved | held out |
| reservations | capacities and counts proved, two kinds of state | held out |
| tickets | a status workflow, `always next`, query strings | held out |

*Dev* tasks' transcripts are read to decide what to change. *Held-out* tasks' are not
(their scores are), so a change that only fits the dev tasks shows up as a gap.
Every task has `reference.ol`, which proves and passes its test (`run_epoch.py --refs`).

## Models

- Through fal.ai's OpenRouter endpoint (the agent loop above): `qwen/qwen3.8-27b`
  (5 trials per task), `qwen/qwen3.5-9b` (3), `qwen/qwen3.6-35b-a3b` (2; 3B active).
- As Claude Code subagents (`subagent/`): `claude-sonnet` as a ceiling, `claude-haiku` as
  a small fast model. They get the same files and the same `ol` tools (`olbox.py`, every
  call logged as a turn), in a run directory outside the repo, and are told not to read
  anything else. Their agent loop is Claude Code's, not the harness's, so they are their
  own series, not a like-for-like comparison.

## Metrics (`analyze.py`)

- **solve rate**: proves under `--strict` and passes every hidden test.
- **mean score**: hidden tests passed, averaged.
- **proved**: the final program passes `ol check --strict`.
- **turns to proved**: the turn of the first clean `ol check --strict` (40 if never):
  how *fast* a model gets a proved program.
- **first errors**: the first error of every failed `ol check`, by kind (parse, unbound,
  type, tuple, proof_key, proof_answers, proof_property, ...): where the turns go.
- cost (from the API's own accounting) and time per run.

## Running

```
python llm_eval/run_epoch.py --refs                     # references prove and pass
python llm_eval/run_epoch.py N "label" [--commit REV]    # an epoch (resumable)
python llm_eval/subagent/subrun.py prepare|finish ...    # a Claude Code subagent run
python llm_eval/analyze.py llm_eval/runs/epoch-NN        # summary.md, results.jsonl
python llm_eval/post_tracker.py                          # the tracker page
python llm_eval/rescore.py N TASK                        # after fixing a test
```

`--commit` builds the language from an older commit, so an epoch can be extended (more
tasks, models, trials) without changing what it measures. API failures (fal allows 10
requests at once) are retried and never counted against a model.
