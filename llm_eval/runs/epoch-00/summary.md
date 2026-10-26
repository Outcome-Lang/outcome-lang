# Epoch 0: baseline: main 5a6d96d, LANGUAGE.md as is

commit d89d46d, harness v1, 5 trials, max 40 turns, 18 runs left out for API failures

## qwen/qwen3.8-27b

solve rate **0%**, mean hidden-test score 37%, proved 11%, failed checks before a proof 7.67 (mean), median turns to proved 32, to compile 13, mean cost $0.406, median 1597 s

| task | runs | solve | score | proved | failed checks before a proof | turns to proved |
|---|---|---|---|---|---|---|
| bookmarks | 3 | 0% | 32% | 0% | 9 | 40 |
| polls | 3 | 0% | 54% | 33% | 9 | 34 |
| inventory | 3 | 0% | 24% | 0% | 5 | 17 |

first errors of failed `ol check` runs: unbound 25, proof_answers 21, type 15, parse 12, proof_key 11, proof_property 9, other 8, module 6, tuple 1

## qwen/qwen3.5-9b

solve rate **0%**, mean hidden-test score 0%, proved 0%, failed checks before a proof 12 (mean), median turns to proved 40, to compile 40, mean cost $0.181, median 442 s

| task | runs | solve | score | proved | failed checks before a proof | turns to proved |
|---|---|---|---|---|---|---|
| bookmarks | 3 | 0% | 0% | 0% | 16.33 | 40 |
| polls | 3 | 0% | 0% | 0% | 8 | 40 |
| inventory | 3 | 0% | 0% | 0% | 10.33 | 40 |
| reservations | 2 | 0% | 0% | 0% | 11 | 26.5 |
| tickets | 2 | 0% | 0% | 0% | 15 | 38.5 |

first errors of failed `ol check` runs: parse 133, unbound 18, other 10, type 7, module 3, tuple 1

## qwen/qwen3.6-35b-a3b

solve rate **0%**, mean hidden-test score 14%, proved 9%, failed checks before a proof 6.91 (mean), median turns to proved 40, to compile 40, mean cost $0.287, median 939 s

| task | runs | solve | score | proved | failed checks before a proof | turns to proved |
|---|---|---|---|---|---|---|
| bookmarks | 3 | 0% | 4% | 33% | 8.33 | 40 |
| polls | 3 | 0% | 0% | 0% | 5.33 | 40 |
| inventory | 3 | 0% | 24% | 0% | 6.67 | 40 |
| reservations | 1 | 0% | 64% | 0% | 10 | 40 |
| tickets | 1 | 0% | 0% | 0% | 5 | 19 |

first errors of failed `ol check` runs: unbound 39, parse 28, type 4, proof_answers 3, other 2, proof_property 2, tuple 2, module 1

## claude-code/claude-haiku

solve rate **100%**, mean hidden-test score 100%, proved 100%, failed checks before a proof 9 (mean), median turns to proved 7, to compile 1, mean cost $0.0, median 700 s

| task | runs | solve | score | proved | failed checks before a proof | turns to proved |
|---|---|---|---|---|---|---|
| bookmarks | 1 | 100% | 100% | 100% | 7 | 7 |
| polls | 1 | 100% | 100% | 100% | 7 | 7 |
| inventory | 1 | 100% | 100% | 100% | 7 | 7 |
| reservations | 1 | 100% | 100% | 100% | 12 | 12 |
| tickets | 1 | 100% | 100% | 100% | 12 | 12 |

first errors of failed `ol check` runs: proof_key 30, proof_answers 8, proof_property 3, type 2, unbound 2, parse 1

## claude-code/claude-sonnet

solve rate **100%**, mean hidden-test score 100%, proved 100%, failed checks before a proof 3.6 (mean), median turns to proved 3, to compile 0, mean cost $0.0, median 261 s

| task | runs | solve | score | proved | failed checks before a proof | turns to proved |
|---|---|---|---|---|---|---|
| bookmarks | 1 | 100% | 100% | 100% | 1 | 1 |
| polls | 1 | 100% | 100% | 100% | 3 | 3 |
| inventory | 1 | 100% | 100% | 100% | 3 | 3 |
| reservations | 1 | 100% | 100% | 100% | 4 | 4 |
| tickets | 1 | 100% | 100% | 100% | 7 | 7 |

first errors of failed `ol check` runs: proof_key 16, proof_property 2

