# outcome-lang for VS Code

Language support for `.ol` programs: a language server plus syntax highlighting.

## What it does

- **Diagnostics from two checkers.**
  - *Built-in (`ol`)*: a TypeScript port of the compiler's parser and type checker. It runs on
    every keystroke and reports the same messages at the same positions as the compiler. It
    also keeps going after the first error.
  - *Compiler (`ol check`)*: the real compiler, including the verified checker and the
    property proofs (`always`, `always next`). This is the only one that can say "cannot prove
    this property", and those errors link to the rule that may break the property. It runs on
    open and save by default, on the unsaved text, checked in place so a served client
    (`serve client "x.ol"`) is found and checked too. When it accepts a buffer, the built-in
    errors for that exact text are dropped, so the compiler always has the last word. The
    status bar shows its result.
- **Hover**: relation and message signatures with their doc comment, their outcomes (`key`,
  `answers`, `always`, `share`, `keep`, `limit`, `prefer`, `own`, `promise`, `foreign`) and
  how many rules write and read them; function signatures with inferred result types; variable
  types; newtypes, refinements, enums and names for types; builtin docs. The views the compiler
  makes are known too: a route's requests (`home(rid)`, `toggle#bad(rid)`, `unrouted(rid)`),
  `R#updated`, `R#deleted`, `R#missing`, `R#exists`, `O#next` and `answer_response`.
- **Navigation**: go to definition, find references and highlight for relations, columns
  (`key`/`answers` columns too), functions, types and rule variables (a route's values go to
  the `{id: TodoId}` in its path); rename; outline (routes with their values, enums with their
  cases and values).
- **Editing**: completion (relations and functions as snippets with their columns, variables
  in scope, builtins, declaration snippets for every declaration from `route` to `own`, types),
  signature help with column names inside atoms, and inlay hints naming the column of each
  `_`, constant or expression argument (`outcomeLang.inlayHints.columnNames`).
- **Page templates** (`page { ... }`): HTML highlighting, with outcome-lang inside `{...}`,
  `{for ...}` / `{/for}`, `{if ...}` / `{/if}`, `#kind[key]` and `attr={...}`. The template is
  read into the same rules the compiler makes from it, so its errors, hover, go to definition,
  references and rename work inside it too. The outline lists the page's named elements.
  `{with ...}` / `{/with}` draws at most once and keeps the key from above.
- **Parts** (`part changes-tab(p: int) { ... }`, drawn by `<changes-tab p={p}/>`): a part may be
  declared in any file the program uses. Each use is written out into the page's rules as the
  compiler does it, with the compiler's errors (no such part, a part using itself, missing or
  unknown parameters, contents or `#name` on the tag, two parts with one name); an error inside a
  part from another file is shown at its tag. Go to definition from a tag (and from its
  attributes, to the parameters) into the part's file, hover with the part's signature,
  references across the program's files, completion of part names after `<` and of the
  parameters inside a tag, signature help in a tag, parts in the outline.
- **Columns by name** (`automation(id: a, prio: p, ..)`): put in column order before checking,
  with the compiler's errors (unknown column with the closest name, a column given twice,
  missing columns, `..` in a head, misplaced arguments). A named column hovers and goes to its
  declaration like any column; completion inside an atom offers `col:` for each column and `..`.
- **Programs of several files**: the compiler merges the files a program uses, so the checker
  knows in each file what the program's other files declare (relations, functions, types, and
  where a relation is kept or keyed). A module opened on its own is checked as part of the
  program that uses it (a `.ol` file in its directory or the two above it with a `use` naming
  it). Go to definition of a relation, column or function declared in another file opens it.
- **Partitions** (`partition R, S by col.`, one or more): the compiler's partition check runs while you type,
  including the "this rule reads more than one partition" error with its reason.
- **Module instances** (`use "std/ratelimit.ol" as signin with attempt = tries, limit = 5.`):
  the module is read and checked with its parameters, and what it exports is known to the
  program as `signin.allowed(...)` and so on (hover, navigation, completion); naming what it
  does not export is an error, as in the compiler. A module file opened on its own is checked
  with its `param`s as the relations and values it is given. When the module cannot be read
  (an unsaved file), rules that name the instance are left to the compiler.
- **Blocks and routes**: `on A { ... }`, `otherwise { ... }`, a relation's block (`state todo(...)
  { key id. keep. limit 1000. ... }`) and `route METHOD "/path/{id: T}" form(...) [as NAME] {
  ...; bad: ...; bad { ... } }` are read into the flat declarations the compiler makes of them,
  so `rid` and a route's values are known in its rules, a `bad:` rule naming a value that did
  not decode is an error, and the route's view (`toggle(rid, id)`, `toggle#bad(rid)`) can be
  read elsewhere.
- **The rest of the language** the built-in checker knows: facts combined with `&&`, `||` and
  `not` in a body, aggregates in a rule head (`collect(e)`, `count()`, `sum(e)`, `min(e)`,
  `max(e)`), `to net ... reply json(...)` and its `NAME_reply` / `NAME_data` inputs, records and
  `r with (f: e)`, `type` names, enums with and without values and exhaustive `match`,
  `newtype` and `refine` (a refinement's condition inside another type is an error, as in the
  compiler), options and results (`some(x) = e`, `ok<E>(x)`, `err<T>(e)`), `x in e` and `(k, x) in
  enumerate(l)`, `html`, `update` / `upsert` / `delete` / `add` / `keep` / `rebuild` / `prefer` /
  `own` / `limit` with the compiler's checks on them (a missing `keep`, a `next` rule beside an
  `update`, an owner without a key, ...), `answers ... else`, `promise` and `foreign`, desktop
  apps (`desktop`, `terminal`, the host's relations), single-quoted strings and the `\r \e \'`
  escapes, and inputs read from a stored table. The comma form of `answers` is a warning, as in
  the compiler. Proofs (including a refinement's condition where a value is made) and the
  contracts of `to net` are checked by the compiler; while you type, only their headers, where their
  secrets go and how their sources are written.
- **Semantic highlighting**: relations get the `relation` token type with an
  `input`/`state`/`view`/`output` modifier, so you can color them by role. For example:

  ```json
  "editor.semanticTokenColorCustomizations": {
    "rules": { "relation.state:outcome-lang": "#c586c0", "relation.input:outcome-lang": "#4ec9b0" }
  }
  ```

- **Commands**: *outcome-lang: Check with the verified compiler* (also from the status bar) and
  *outcome-lang: Run as a web server* (`ol run FILE --port N --db FILE.sqlite`, or `bash ol.sh`
  fallback if `ol` is not on `PATH`), which serves this machine only (`127.0.0.1`).

## The compiler

By default the extension looks for a native `ol` binary on `PATH` (or in `OL_BIN`) and runs
`ol check` directly — working natively on Linux, macOS, and Windows without Docker. If `ol` is
not on `PATH`, it falls back to running the checkout's built binary (`runtime/_build/default/bin/ol.exe`)
inside the Docker image named in `ol.sh`.

In a folder you have not told VS Code to trust, neither the compiler nor *Run as a web server*
starts, since the compiler may be one that the folder brings; the built-in checks, highlighting
and navigation work. Settings:

| setting | default | |
|---|---|---|
| `outcomeLang.compiler.trigger` | `onSave` | `onType` also checks shortly after each edit; `off` never runs it |
| `outcomeLang.compiler.command` | `[]` | your own command: program on stdin, `${root}` is the checkout |
| `outcomeLang.compiler.root` | `""` | the checkout, if it is not above the file |

`command` and `root` decide what is run on your machine, so they are read from your user settings
only, not from a workspace's. A `command` that is not a path is looked for on `PATH` (on Windows,
an `.exe`), never in the workspace.

## Standalone LSP (Neovim, Helix, Zed, Emacs)

The language server (`dist/server.js`, exposed as the `outcome-lang-lsp` npm bin) speaks
standard LSP over `--stdio` and works with any editor:

```sh
# Install or link from editors/vscode/
npm ci && npm run build
node editors/vscode/dist/server.js --stdio
```

**Neovim (`nvim-lspconfig` / `vim.lsp.config`)**:

```lua
vim.lsp.config("outcome_lang", {
  cmd = { "outcome-lang-lsp", "--stdio" },
  filetypes = { "ol" },
  root_markers = { "codestyles.ol", ".git" },
})
vim.lsp.enable("outcome_lang")
```

**Helix (`languages.toml`)**:

```toml
[[language]]
name = "outcome-lang"
file-types = ["ol"]
language-servers = ["outcome-lang-lsp"]

[language-server.outcome-lang-lsp]
command = "outcome-lang-lsp"
args = ["--stdio"]
```

## Development

```
npm install
npm test                # built-in checker, features, grammar, LSP smoke test
npm test -- --parity    # also: the examples, std, the fixtures, the programs under bench/llm/ and ~350 broken
                        # programs give the same first error as `ol check` (modules with parameters are left
                        # out: the compiler only checks them through an instance)
OL_REPO=../other-checkout npm test -- --parity   # the same, against another checkout's examples and compiler
npm run package         # outcome-lang-0.1.0.vsix
code --install-extension outcome-lang-0.1.0.vsix
```

`src/lang/` mirrors `runtime/lang/` (`lexer.ml`, `parser.ml` with its page templates in `page.ts`, `elab.ml`). When the language
changes, update it there and add a case to the parity corpus in `test/run.ts`. The parity
test shows whether the port has drifted. The server (`dist/server.js --stdio`) works with
any LSP client, not only VS Code.

Browser editors can reuse the same hover, signature help, and completions without
running a server. `npm run build:browser` writes `dist/browser.js`, exposing
`OLLanguage.setFiles({"std/mod.ol": source})` and
`OLLanguage.inspect(source, offset, "cursor" | "hover")`. Run the bundle in a Web
Worker; offsets are UTF-16 string offsets. Only the supplied virtual files are
accessible. `npm run test:browser` checks the browser bundle, including incomplete
calls and the implicit page inputs such as `click(rid: int, kind: str, key: int)`.
