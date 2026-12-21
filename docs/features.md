# Feature coverage

The [example catalog](../examples/catalog.json) is checked against every teaching
source. This map groups the implemented language by purpose; runtime tests cover
edge cases and host behavior that would make a teaching app unnecessarily large.
Full syntax and limits are in the [reference](language.md).

| Feature | Useful program | Further regression coverage |
| --- | --- | --- |
| Input/state/view/output, facts, joins and guards | [todo](../examples/todo/todo.ol) | [examples](../runtime/test/examples_checks.ml) |
| Recursion and stratified negation | [access](../examples/access/access.ol) | [incremental agreement](../runtime/test/incr_agrees.ml) |
| Named atoms, `..`, `on` and relation blocks | [todo](../examples/todo/todo.ol), [guestbook](../examples/guestbook/guestbook.ol) | [named atoms](../runtime/test/named_checks.ml), [blocks](../runtime/test/block_checks.ml) |
| Boolean rule formulas and case patterns | [shipping](../examples/shipping/shipping.ol) | [formulas](../runtime/test/formula_checks.ml), [case patterns](../runtime/test/case_checks.ml) |
| Refinements, nominal types, enums, options and results | [shipping](../examples/shipping/shipping.ol), [grid](../examples/grid/board.ol), [textproc](../examples/textproc/csi.ol) | [nominal types](../runtime/test/nominal_checks.ml) |
| Records, updates, lists, folds and enumeration | [epochs](../examples/epochs/epochs.ol), [casefile](../examples/casefile/casefile.ol) | [enumeration](../runtime/test/in_agrees.ml) |
| `collect`, count, sum, min/max and empty groups | [shop](../examples/shop/shop.ol), [live todo](../examples/todo_live/todo_live_client.ol) | [aggregates](../runtime/test/aggregates_agree.ml) |
| Mutations (state kept unless `rebuild`), precedence and ownership | [projects](../examples/projects/projects.ol), [range](../examples/range/nearby.ol) | [mutations](../runtime/test/mutation_checks.ml), [ownership](../runtime/test/own_checks.ml) |
| Properties, keys, answers and `always next` | [todo](../examples/todo/todo.ol), [notes](../examples/notes/notes.ol) | [requirements](../runtime/test/requirements_checks.ml) |
| Checked input contracts and runtime outcomes | [range](../examples/range/nearby.ol) | [checked outcomes](../runtime/test/checked_outcomes.ml) |
| Promises, foreign outcomes, ports and deadline liveness | [deadlines](../examples/deadlines/jobs.ol), [ports](../examples/ports/words.ol) | [promise effects](../runtime/test/route_checks.ml), [outcome blocks](../runtime/test/block_checks.ml), [liveness/fuzzing](../runtime/test/fuzz_checks.ml) |
| Routes, forms, status replies, cookies and sessions | [notes](../examples/notes/notes.ol), [server template](../examples/notes/server.ol) | [routes](../runtime/test/route_checks.ml) |
| Typed HTML, page templates, parts and `{with}` | [live todo](../examples/todo_live/todo_live_client.ol), [desktop notes](../examples/desktop/notes.ol) | [parts](../runtime/test/part_checks.ml) |
| WebSockets, typed messages and shared/scoped state | [arena](../examples/arena/arena.ol), [live todo](../examples/todo_live/todo_live.ol) | [sharing](../runtime/test/share_agrees.ml) |
| Modules, instances and source policies | [guestbook](../examples/guestbook/guestbook.ol), [codestyles](../examples/codestyles/main.ol) | [modules](../runtime/test/module_checks.ml), [source policies](../runtime/test/codestyles_checks.ml) |
| Network contracts, secret grants and sandbox bounds | [egress](../examples/egress/ask.ol), [delegation](../examples/delegation/client_a.ol) | [egress](../runtime/test/egress_checks.ml), [limits](../runtime/test/limit_checks.ml) |
| Streamed replies (`reply stream`), closed by the program (`NAME_stop`, `stop when`) | [stream](../examples/egress/stream.ol) | [egress](../runtime/test/egress_checks.ml), [net port](../runtime/test/net_port_checks.py), [end to end](../runtime/test/net_stream_checks.py) |
| Bytes, Unicode, integer arithmetic and hashing | [textproc](../examples/textproc/csi.ol), [digest](../examples/digest/digest.ol) | [bytes](../runtime/test/bytes_agrees.ml), [crypto](../runtime/test/crypto_agrees.ml) |
| Schema migrations | [before](../examples/migrations/before.ol), [after](../examples/migrations/after.ol) | [stored migrations](../runtime/test/migrate_checks.ml) |
| Partitions and parallel ticks | [arena](../examples/arena/arena.ol) | [parallel host](../runtime/test/par_agrees.ml) |
| Cold relations (`cold R.`, `index R(c).`: facts stay in SQLite and are read when a tick asks; `--cache SIZE`) | [archive](../examples/archive/archive.ol), [language reference](language.md#running-a-program-and-where-its-state-lives) | [cold](../runtime/test/cold_checks.ml) |
| Transient desktop state (`transient R.`: never in the saved state) | [language reference](language.md#migrations-when-the-state-changes-shape) | [transient](../runtime/test/transient_checks.ml) |
| Desktop, headless and Cloudflare hosts | [desktop notes](../examples/desktop/notes.ol), [echo](../examples/headless/echo.ol), [casefile](../examples/casefile/casefile.ol) | [headless effects](../runtime/headless/checks.ml), [desktop shim](../runtime/desktop/shim_check.ml) |
| Replay, remote workers, generated native/Wasm code | [todo](../examples/todo/todo.ol) as host workload | [remote workers](../runtime/test/remote_checks.ml), [generation](../runtime/test/gen_server.ml), [Wasm](../runtime/test/wasm_carried.ml) |

HTTP examples run natively with `ol run PATH --port 8787 --db NAME.sqlite`
(see [docs/install.md](install.md)). Programs with custom
input facts, such as `range`, run through the example regression suite. Browser
clients are checked and served through their server entry. Desktop, headless,
delegation and Cloudflare examples need the hosts described by their linked
instructions; strict compilation alone does not exercise those external systems.
