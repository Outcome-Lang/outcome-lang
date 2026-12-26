# Project conventions in codestyles.ol

Put `codestyles.ol` at your project's root. It is an ordinary OL program that
receives source facts and emits `violation` facts. Any violation stops compilation.
Functions, joins, negation, and aggregates work as they do in application code.

The repository's [policy](../../codestyles.ol) applies its copy conventions only
to this example. Other examples intentionally teach different styles. To apply
these conventions throughout your own project, remove the `in_example` guards
and make the copy paths relative to your project root.

```sh
ol check examples/codestyles/main.ol --strict
```

[main.ol](main.ol) references text in [copy/en/settings.ol](copy/en/settings.ol).
The policy checks that:

- Text literals in expressions and templates, plus literal accessibility labels,
  placeholders, titles, and alt text, live under `copy/<en|es>/<screen>.ol`.
- Copy files have exactly that directory depth and an `.ol` suffix.
- Functions in those files have a `copy_` prefix.
- Every `p` and `h1` through `h6` has a literal `data-copy` label whose value is
  `heading`, `body`, or `explanation`. Empty elements also require a label.
- No element declares `data-copy="eyebrow"`.

This policy checks **all expression string literals** in its scope. That includes
values used for comparisons, not just visible copy. Import paths and literal
structural attributes such as `class` and `data-copy` have distinct contexts and
are allowed here. Adjust the contexts to suit your convention.

Try replacing `{copy_settings_title()}` with `Settings`, removing a heading's
label, or adding an unused function containing a string to `main.ol`. Each is
rejected at its source location. A label written directly in a template is
visible to this source check; no runtime `attr` proof witness is needed.

## Write a policy

For a standalone project, this requires paragraph and heading labels:

```ol
use "std/codestyles.ol".

fn text_tag(tag: str) =
  let name = lower(tag) in
  name == "p" || name == "h1" || name == "h2" || name == "h3" ||
  name == "h4" || name == "h5" || name == "h6".

view labelled(file: str, line: int, column: int)
labelled(file, line, column) :-
  source_attribute(file, line, column, name, "literal", role), lower(name) == "data-copy",
  (role == "heading" || role == "body" || role == "explanation").

violation(file, line, column, "Give this text element an allowed data-copy label.") :-
  source_element(file, line, column, tag), text_tag(tag),
  not labelled(file, line, column).
```

Add this to centralize expression literals and inline template text:

```ol
violation(file, line, column, "Declare this string in copy/.") :-
  source_string(file, line, column, context, value),
  (context == "expression" || context == "text"), value != "",
  !starts_with(file, "copy/").
```

`violation` has no key: several rules can report the same location. Diagnostics
are sorted and deduplicated; the first twenty are displayed. They must name a
supplied source path and positive line/column numbers. Fix the source or adjust
the policy, then check again.

## Source facts

[std/codestyles.ol](../../std/codestyles.ol) declares the interface:

| Input | Meaning |
| --- | --- |
| `source_file(path)` | Entry point or reachable non-standard OL module |
| `source_string(file, line, column, context, value)` | Authored string or template text |
| `source_element(file, line, column, tag)` | Template element, including part/widget invocations |
| `source_attribute(file, line, column, name, kind, value)` | Attribute on that opening tag; join using file, line, column |
| `source_declaration(file, line, column, kind, name)` | `fn`, `part`, `input`, `state`, `view`, `output`, `type`, `enum`, or `route` |
| `source_import(file, line, column, target)` | Written target of `use`, `serve client`, or `terminal` |

String contexts are `expression`, `text`, `attribute:<name>`, `import`, `route`,
`host`, and `network`. They describe syntax, not inferred human meaning. `text`
includes a desktop window's title. Quoted strings inside template expressions
have context `expression`. Network contracts expose their fixed values and
authored literal fragments, never a host's secret values.

An attribute's kind is `literal`, `expression`, or `flag`. Only `literal` has a
static value; the other two expose an empty value. Tag and attribute names keep
their authored spelling; use `lower` for HTML's case-insensitive names. An expression that happens
to return a constant is still an expression. No policy silently guesses its
value. Template text and attribute locations point at their enclosing opening
tag; expression literals retain their parser locations. Names and paths encoded
as syntax are not expression string literals. Some surface shorthand, such as
relation blocks, has already been expanded by the parser.

## Discovery and limits

Discovery starts beside the entry point and walks upward to the nearest
`codestyles.ol`, stopping at a Git checkout/worktree boundary or filesystem root.
`OL_CODESTYLES=FILE` names a policy instead; a sandboxed compile (`--sandbox`) runs
only one named that way, because one found beside the program may have come with it.
A nearer policy defines a separate project; policies are not inherited or
combined. Paths are relative to the policy directory with `/` separators.
Canonical paths prevent `copy/../elsewhere.ol` or a symlink from masquerading as
an allowed copy file. Modules outside the policy root have absolute paths.

The check visits the entry point and reachable `use`, `serve client`, and
`terminal` modules, once per canonical file. Imports beginning with `std/` that
resolve inside the standard library are excluded from the source inventory.
Unused functions and parts in visited files
are checked. Unreferenced files, CSS, JS, HTML shells, generated runtime strings,
and DOM nodes written directly as OL facts are outside this syntax inventory.
Concatenated `html` is exposed as string expressions, not parsed into elements.
For a whole repository, check each application entry point in CI.

Policies are compiled and evaluated afresh before native compilation, including
`check`, `run`, dev mode, builds, and code generation. Proof-cache hits do not skip
them. The policy and its imports are watched in dev mode once loaded; restart
dev mode when adding a project's first policy file. Checking `codestyles.ol`
itself compiles the policy without recursively applying it. Browser-only
compilation has no filesystem discovery.

Policies may use views and functions, but no state or host effects. Their only
inputs are the source facts and their only output is `violation`. Deferred runtime
checks are refused. Evaluation has a fuel budget; exhausting it rejects the
check instead of reporting success.

The source extractor and policy runner are trusted compiler code, covered by
regression tests. They check this concrete source tree and do not add a Rocq
theorem about application runs. Semantic classifications still need honest
labels: a short explanation renamed `heading` is not detected automatically.
