# Epoch 0: baseline: main 5a6d96d, LANGUAGE.md as is

commit d89d46d, harness v1, 3 trials, max 40 turns

## qwen/qwen3.8-27b

solve rate **0%**, mean hidden-test score 37%, proved 11%, median turns to proved 32, to compile 13, mean cost $0.406, median 1597 s

| task | solve | score | proved | turns to proved |
|---|---|---|---|---|
| bookmarks | 0% | 32% | 0% | 40 |
| polls | 0% | 54% | 33% | 34 |
| inventory | 0% | 24% | 0% | 17 |

first errors of failed `ol check` runs: unbound 25, proof_answers 21, type 15, parse 12, proof_key 11, proof_property 9, other 8, module 6, tuple 1

## qwen/qwen3.5-9b

solve rate **0%**, mean hidden-test score 0%, proved 0%, median turns to proved 40, to compile 40, mean cost $0.19, median 454 s

| task | solve | score | proved | turns to proved |
|---|---|---|---|---|
| bookmarks | 0% | 0% | 0% | 40 |
| polls | 0% | 0% | 0% | 40 |
| inventory | 0% | 0% | 0% | 40 |

first errors of failed `ol check` runs: parse 88, other 10, type 6, module 3, unbound 3, tuple 1

## qwen/qwen3.6-35b-a3b

solve rate **0%**, mean hidden-test score 9%, proved 11%, median turns to proved 40, to compile 40, mean cost $0.3, median 959 s

| task | solve | score | proved | turns to proved |
|---|---|---|---|---|
| bookmarks | 0% | 4% | 33% | 40 |
| polls | 0% | 0% | 0% | 40 |
| inventory | 0% | 24% | 0% | 40 |

first errors of failed `ol check` runs: parse 28, unbound 25, other 2, proof_answers 2, tuple 2, module 1, type 1

## claude-code/claude-sonnet

solve rate **100%**, mean hidden-test score 100%, proved 100%, median turns to proved 1, to compile 0, mean cost $0.0, median 139 s

| task | solve | score | proved | turns to proved |
|---|---|---|---|---|
| bookmarks | 100% | 100% | 100% | 1 |

first errors of failed `ol check` runs: proof_key 1

