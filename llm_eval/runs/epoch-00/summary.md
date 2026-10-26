# Epoch 0: baseline: main 5a6d96d, LANGUAGE.md as is

commit d89d46d, harness v1, 5 trials, max 40 turns, 18 runs left out for API failures

## qwen/qwen3.8-27b

solve rate **0%**, mean hidden-test score 37%, proved 11%, median turns to proved 32, to compile 13, mean cost $0.406, median 1597 s

| task | solve | score | proved | turns to proved |
|---|---|---|---|---|
| bookmarks | 0% | 32% | 0% | 40 |
| polls | 0% | 54% | 33% | 34 |
| inventory | 0% | 24% | 0% | 17 |

first errors of failed `ol check` runs: unbound 25, proof_answers 21, type 15, parse 12, proof_key 11, proof_property 9, other 8, module 6, tuple 1

## qwen/qwen3.5-9b

solve rate **0%**, mean hidden-test score 0%, proved 0%, median turns to proved 40, to compile 40, mean cost $0.181, median 442 s

| task | solve | score | proved | turns to proved |
|---|---|---|---|---|
| bookmarks | 0% | 0% | 0% | 40 |
| polls | 0% | 0% | 0% | 40 |
| inventory | 0% | 0% | 0% | 40 |
| reservations | 0% | 0% | 0% | 26.5 |
| tickets | 0% | 0% | 0% | 38.5 |

first errors of failed `ol check` runs: parse 133, unbound 18, other 10, type 7, module 3, tuple 1

## qwen/qwen3.6-35b-a3b

solve rate **0%**, mean hidden-test score 14%, proved 9%, median turns to proved 40, to compile 40, mean cost $0.287, median 939 s

| task | solve | score | proved | turns to proved |
|---|---|---|---|---|
| bookmarks | 0% | 4% | 33% | 40 |
| polls | 0% | 0% | 0% | 40 |
| inventory | 0% | 24% | 0% | 40 |
| reservations | 0% | 64% | 0% | 40 |
| tickets | 0% | 0% | 0% | 19 |

first errors of failed `ol check` runs: unbound 39, parse 28, type 4, proof_answers 3, other 2, proof_property 2, tuple 2, module 1

## claude-code/claude-haiku

solve rate **100%**, mean hidden-test score 100%, proved 100%, median turns to proved 7, to compile 1, mean cost $0.0, median 700 s

| task | solve | score | proved | turns to proved |
|---|---|---|---|---|
| bookmarks | 100% | 100% | 100% | 7 |
| polls | 100% | 100% | 100% | 7 |
| inventory | 100% | 100% | 100% | 7 |
| reservations | 100% | 100% | 100% | 12 |
| tickets | 100% | 100% | 100% | 12 |

first errors of failed `ol check` runs: proof_key 30, proof_answers 8, proof_property 3, type 2, unbound 2, parse 1

## claude-code/claude-sonnet

solve rate **100%**, mean hidden-test score 100%, proved 100%, median turns to proved 3, to compile 0, mean cost $0.0, median 261 s

| task | solve | score | proved | turns to proved |
|---|---|---|---|---|
| bookmarks | 100% | 100% | 100% | 1 |
| polls | 100% | 100% | 100% | 3 |
| inventory | 100% | 100% | 100% | 3 |
| reservations | 100% | 100% | 100% | 4 |
| tickets | 100% | 100% | 100% | 7 |

first errors of failed `ol check` runs: proof_key 16, proof_property 2

