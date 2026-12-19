# Standard modules

Import a module with `use "std/NAME.ol".`. The compiler resolves `std/` from
the checkout or `OL_STD`. Modules are OL source, not implicit builtins: their
declarations and contracts join the importing program. An instance can rename
relations and supply parameters, as in the guestbook's rate limiters.

| Module | Purpose | Example or executable coverage |
| --- | --- | --- |
| [lists.ol](../std/lists.ol) | Integer-list size, membership, sums, extrema and positions | Helpers are defined in the module; [module checks](../runtime/test/module_checks.ml) exercise the module system |
| [text.ol](../std/text.ol) | Whitespace normalization, lines, labels and deterministic codes | [arena](../examples/arena/arena.ol) |
| [money.ol](../std/money.ol) | Exact integer cents, decimal parsing and formatting | [shop](../examples/shop/shop.ol) |
| [ratelimit.ol](../std/ratelimit.ol) | Stateful admission windows, instantiated per policy | [guestbook](../examples/guestbook/guestbook.ol) |
| [ws.ol](../std/ws.ol) | WebSocket connection tracking | [arena](../examples/arena/arena.ol) |
| [json.ol](../std/json.ol) | JSON string, member, array and object encoding | [headless](../examples/headless/echo.ol) |
| [desktop.ol](../std/desktop.ol) | Desktop input/output relations and helpers | [desktop notes](../examples/desktop/notes.ol) |
| [headless.ol](../std/headless.ol) | Headless event and effect protocol with checked inputs | [headless echo](../examples/headless/echo.ol) |
| [term.ol](../std/term.ol) | Stateful terminal model | [terminal conformance](../runtime/test/term_conform.ml) |
| [highlight.ol](../std/highlight.ol) | Text highlighting helpers | `hl_lang` and `hl_lines` are documented in the module header |
| [codestyles.ol](../std/codestyles.ol) | Source facts and source-policy violations | [source policies](../examples/codestyles/main.ol) |

`lists.ol` is specialized to the types in its declarations; OL does not have
user-defined polymorphic functions. `text.mix` and `text.code_of` produce
deterministic codes, not cryptographic randomness. Host modules describe
interfaces; importing one does not provide an OS host or start a process.
See [the language reference](language.md) for builtins, including byte versus
character lengths, hashing, integer semantics, typed HTML and JSON replies.
