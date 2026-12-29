# Standard modules

Import a module with `use "std/NAME.ol".`. The compiler resolves `std/` from
the checkout or `OL_STD`. Modules are OL source, not implicit builtins: their
declarations and contracts join the importing program. An instance can rename
relations and supply parameters, as in the guestbook's rate limiters.

| Module | Purpose | Example or executable coverage |
| --- | --- | --- |
| [lists.ol](../std/lists.ol) | Generic list helpers (`size<T>`, `has<T>`, `append<T>`, `concat<T>`, `head_opt<T>`, `last_opt<T>`, `nth_opt<T>`, `index_of<T>`, `take<T>`, `drop<T>`, `firsts<A, B>`, `seconds<A, B>`) plus `range`, `abs`, `imin`, `imax`, `clamp`, and integer sums/extrema | [phase3 checks](../runtime/test/phase3_checks.ml), [module checks](../runtime/test/module_checks.ml), [ergonomics checks](../runtime/test/ergonomics_checks.ml) |
| [text.ol](../std/text.ol) | Whitespace normalization, `trim`, `pad_left`, linear `lines`, `int_lenient`, `utc_date`/`utc_datetime`, labels and deterministic codes | [arena](../examples/arena/arena.ol), [ergonomics checks](../runtime/test/ergonomics_checks.ml) |
| [money.ol](../std/money.ol) | Exact integer cents, decimal parsing and formatting | [shop](../examples/shop/shop.ol) |
| [ratelimit.ol](../std/ratelimit.ol) | Stateful admission windows, instantiated per policy | [guestbook](../examples/guestbook/guestbook.ol) |
| [ws.ol](../std/ws.ol) | WebSocket connection tracking | [arena](../examples/arena/arena.ol) |
| [json.ol](../std/json.ol) | JSON string, member, array and object encoding | String/array/object JSON builders |
| [codestyles.ol](../std/codestyles.ol) | Source facts and source-policy violations | [source policies](../examples/codestyles/main.ol) |

*Host-specific modules (`desktop.ol`, `term.ol`, `highlight.ol`, `headless.ol`) live in the satellite repositories [`Outcome-Lang/desktop`](https://github.com/Outcome-Lang/desktop) and [`Outcome-Lang/headless`](https://github.com/Outcome-Lang/headless).*

`lists.ol` uses generic `fn<T>` definitions instantiated automatically at call
sites (`size`, `has`, `append`, `nth_opt`, etc. work on any `list<T>`).
`text.mix` and `text.code_of` produce deterministic codes, not cryptographic
randomness. Host modules describe interfaces; importing one does not provide an
OS host or start a process. See [the language reference](language.md) for
builtins, including byte versus character lengths, hashing, checked 62-bit
integer arithmetic (`checked_add`/`checked_sub`/`checked_mul`/`checked_neg`),
typed HTML and JSON replies.
