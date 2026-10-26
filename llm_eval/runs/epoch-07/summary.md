# Epoch 7: the answer checker reads looked-up facts' columns (witnesses, proved in Answers.v)

commit 27efb52, harness v1, 1 trials, max 40 turns

## claude-code/claude-haiku

solve rate **100%**, mean hidden-test score 100%, proved 100%, failed checks before a proof 2.47 (mean), median turns to proved 2, to compile 0, mean cost $0.0, median 303 s

| task | runs | solve | score | proved | failed checks before a proof | turns to proved |
|---|---|---|---|---|---|---|
| bookmarks | 3 | 100% | 100% | 100% | 1 | 1 |
| polls | 3 | 100% | 100% | 100% | 0.67 | 1 |
| inventory | 3 | 100% | 100% | 100% | 4.67 | 5 |
| reservations | 3 | 100% | 100% | 100% | 4.33 | 4 |
| tickets | 3 | 100% | 100% | 100% | 1.67 | 2 |

first errors of failed `ol check` runs: proof_key 17, type 10, proof_answers 4, other 3, proof_property 3, unbound 1

